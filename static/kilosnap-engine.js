/**
 * KiloSnap v2 Local Image Engine (100% On-Device, Zero Server Uploads)
 * - Adaptive Concurrency Pool (Desktop 2-4 parallel, Mobile/iOS 1 serial)
 * - Explicit Memory GC Hygiene (ImageBitmap.close + Canvas 0x0 reset + ObjectURL cleanup)
 * - Exact Pixel Dimensions / Aspect Ratio (Smart Crop or Fit Pad) + Binary-Search Exact KB
 * - Zero-Dependency Pure JS Multi-Page PDF 1.4 Builder (JPEG DCTDecode)
 * - Client-Side EXIF & GPS Header Inspector (Privacy Shield)
 * - Canvas Watermarking (Corner Text Free | Diagonal Tiled Pro | Transparent Logo PNG Pro)
 * - Batch Sequential Renaming (Pro) + STORE-Mode ZIP Packager + Lazy HEIC Decoder
 */

(() => {
  "use strict";

  const CFG = window.KILOSNAP_CONFIG || {};
  const PRESET = CFG.preset || {};

  // -----------------------------------------------------------------------
  // State
  // -----------------------------------------------------------------------
  const state = {
    isPro: Boolean(CFG.proActive),
    licenseMasked: CFG.licenseMasked || "",
    freeLimit: Number(CFG.freeLimit || 10),
    freeDailyLimit: Number(CFG.freeDailyLimit || 20),
    freePdfLimit: Number(CFG.freePdfLimit || 5),
    freePdfDailyLimit: Number(CFG.freePdfDailyLimit || 10),
    deviceId: getOrCreateDeviceId(),
    drawerOpen: Boolean(PRESET.open_drawer),
    activeDrawerTab: PRESET.open_drawer || "resize",
    settings: {
      mode: PRESET.mode || "exact_kb",
      targetKB: Number(PRESET.target_kb || 150),
      quality: Number(PRESET.quality || 85),
      format: (PRESET.output_format || "jpg").toLowerCase(),
      bgColor: PRESET.bg_color || "#FFFFFF",
      maxWidth: PRESET.max_width ? Number(PRESET.max_width) : 0,
      // Resize & Crop
      resizePreset: PRESET.resize_preset || "original",
      exactW: PRESET.exact_w ? Number(PRESET.exact_w) : 0,
      exactH: PRESET.exact_h ? Number(PRESET.exact_h) : 0,
      cropMode: PRESET.crop_mode || "crop", // "crop" | "fit"
      // Watermark
      wmMode: PRESET.wm_mode || "off", // "off" | "corner" | "tiled" | "logo"
      wmText: PRESET.wm_text || "© KiloSnap",
      wmOpacity: 35,
      wmScale: 24,
      wmLogoImg: null,
      wmLogoName: "",
      // Bulk Rename (Pro)
      renameEnabled: false,
      renamePrefix: "Photo-",
      renameStart: 1,
      renamePad: 3,
    },
    items: [],
    pendingOverflowFiles: null,
    pendingProAction: null,
    isProcessing: false,
    runToken: 0,
  };

  const RESIZE_PRESETS = {
    original: { w: 0, h: 0, aspect: 0 },
    "600x600": { w: 600, h: 600, aspect: 1 },
    "1:1": { w: 0, h: 0, aspect: 1 },
    "1080x1350": { w: 1080, h: 1350, aspect: 4 / 5 },
    "4:5": { w: 0, h: 0, aspect: 4 / 5 },
    "9:16": { w: 0, h: 0, aspect: 9 / 16 },
    "16:9": { w: 0, h: 0, aspect: 16 / 9 },
    custom: { w: 0, h: 0, aspect: 0 },
  };

  const IS_MOBILE =
    /iPhone|iPad|iPod|Android/i.test(navigator.userAgent) ||
    (navigator.platform === "MacIntel" && navigator.maxTouchPoints > 1);
  const CONCURRENCY = IS_MOBILE
    ? 1
    : Math.min(4, Math.max(2, (navigator.hardwareConcurrency || 4) - 1));

  let heicLibPromise = null;
  let heicSerialChain = Promise.resolve();
  let webpEncodeSupported = null;
  let itemIdSeq = 1;

  // -----------------------------------------------------------------------
  // Helpers
  // -----------------------------------------------------------------------
  const $ = (id) => document.getElementById(id);

  function getOrCreateDeviceId() {
    try {
      let id = localStorage.getItem("ks_device_id");
      if (!id || id.length < 12) {
        id =
          "dev_" +
          (crypto.randomUUID
            ? crypto.randomUUID().replace(/-/g, "")
            : Array.from(crypto.getRandomValues(new Uint8Array(16)))
                .map((b) => b.toString(16).padStart(2, "0"))
                .join(""));
        localStorage.setItem("ks_device_id", id);
      }
      return id;
    } catch {
      return "dev_ephemeral_" + Math.random().toString(36).slice(2, 14);
    }
  }

  // -----------------------------------------------------------------------
  // Daily Free Quota Tracking (localStorage by local calendar date)
  // -----------------------------------------------------------------------
  const DAILY_STORAGE_KEY = "ks_daily_usage_v1";
  let memoryDailyUsage = null;

  function getLocalDateKey() {
    const d = new Date();
    const y = d.getFullYear();
    const m = String(d.getMonth() + 1).padStart(2, "0");
    const day = String(d.getDate()).padStart(2, "0");
    return `${y}-${m}-${day}`;
  }

  function getDailyUsage() {
    const today = getLocalDateKey();
    try {
      const raw = localStorage.getItem(DAILY_STORAGE_KEY);
      if (raw) {
        const parsed = JSON.parse(raw);
        if (parsed && parsed.date === today) {
          return {
            date: today,
            images: Math.max(0, Number(parsed.images || 0)),
            pdfPages: Math.max(0, Number(parsed.pdfPages || 0)),
          };
        }
      }
    } catch {
      if (memoryDailyUsage && memoryDailyUsage.date === today) {
        return { ...memoryDailyUsage };
      }
    }
    const fresh = { date: today, images: 0, pdfPages: 0 };
    saveDailyUsage(fresh);
    return fresh;
  }

  function saveDailyUsage(usage) {
    memoryDailyUsage = { ...usage };
    try {
      localStorage.setItem(DAILY_STORAGE_KEY, JSON.stringify(usage));
    } catch {
      // fallback to memoryDailyUsage if storage is unavailable
    }
  }

  function addDailyUsage(imgDelta = 0, pdfPagesDelta = 0) {
    if (!imgDelta && !pdfPagesDelta) return;
    const usage = getDailyUsage();
    usage.images = Math.max(0, usage.images + imgDelta);
    usage.pdfPages = Math.max(0, usage.pdfPages + pdfPagesDelta);
    saveDailyUsage(usage);
    updateProBadgesUI();
  }

  function getDailyRemaining() {
    const usage = getDailyUsage();
    const uncountedInQueue = state.items.filter((i) => !i.countedInDaily).length;
    return {
      imgUsed: usage.images,
      imgLeft: Math.max(0, state.freeDailyLimit - (usage.images + uncountedInQueue)),
      pdfUsed: usage.pdfPages,
      pdfLeft: Math.max(0, state.freePdfDailyLimit - usage.pdfPages),
    };
  }

  function formatBytes(bytes) {
    if (!Number.isFinite(bytes) || bytes < 0) return "0 B";
    if (bytes < 1024) return `${bytes} B`;
    if (bytes < 1024 * 1024) return `${(bytes / 1024).toFixed(1)} KB`;
    return `${(bytes / (1024 * 1024)).toFixed(2)} MB`;
  }

  function escapeHtml(str) {
    return String(str ?? "")
      .replace(/&/g, "&amp;")
      .replace(/</g, "&lt;")
      .replace(/>/g, "&gt;")
      .replace(/"/g, "&quot;");
  }

  function replaceExt(filename, newExt) {
    const clean = filename.replace(/\.[^.]+$/, "");
    return `${clean}.${newExt}`;
  }

  function computeOutputName(item, indexInList, ext) {
    if (state.isPro && state.settings.renameEnabled) {
      const prefix = (state.settings.renamePrefix || "Photo-").replace(/[\\/:*?"<>|]/g, "");
      const num = Math.max(0, Number(state.settings.renameStart || 1)) + indexInList;
      const pad = Math.min(6, Math.max(1, Number(state.settings.renamePad || 3)));
      return `${prefix}${String(num).padStart(pad, "0")}.${ext}`;
    }
    return replaceExt(item.name, ext);
  }

  function showToast(msg) {
    const el = $("ksToast");
    if (!el) return;
    el.textContent = msg;
    el.classList.add("show");
    clearTimeout(el._timer);
    el._timer = setTimeout(() => el.classList.remove("show"), 2800);
  }

  // -----------------------------------------------------------------------
  // Lightweight Client-Side EXIF / GPS Header Inspector (Privacy Shield)
  // -----------------------------------------------------------------------
  async function inspectExifHeader(file) {
    const result = { hasExif: false, hasGps: false };
    try {
      const slice = await file.slice(0, 65536).arrayBuffer();
      const view = new DataView(slice);
      if (view.byteLength < 12) return result;

      // JPEG SOI 0xFFD8
      if (view.getUint16(0, false) === 0xffd8) {
        let offset = 2;
        while (offset + 4 < view.byteLength) {
          const marker = view.getUint16(offset, false);
          offset += 2;
          if (marker === 0xffda || marker === 0xffd9) break; // SOS / EOI
          if ((marker & 0xff00) !== 0xff00) break;
          const segLen = view.getUint16(offset, false);
          if (segLen < 2 || offset + segLen > view.byteLength) break;

          // APP1 (0xFFE1) -> check "Exif\0\0"
          if (marker === 0xffe1 && segLen >= 16) {
            if (
              view.getUint8(offset + 2) === 0x45 &&
              view.getUint8(offset + 3) === 0x78 &&
              view.getUint8(offset + 4) === 0x69 &&
              view.getUint8(offset + 5) === 0x66
            ) {
              result.hasExif = true;
              const tiffStart = offset + 8;
              if (tiffStart + 8 < view.byteLength) {
                const littleEndian = view.getUint16(tiffStart, false) === 0x4949;
                const ifd0Offset = view.getUint32(tiffStart + 4, littleEndian);
                const ifdPos = tiffStart + ifd0Offset;
                if (ifdPos + 2 < view.byteLength) {
                  const entries = view.getUint16(ifdPos, littleEndian);
                  for (let i = 0; i < entries; i++) {
                    const entryPos = ifdPos + 2 + i * 12;
                    if (entryPos + 12 > view.byteLength) break;
                    const tag = view.getUint16(entryPos, littleEndian);
                    if (tag === 0x8825) {
                      // GPSInfoIFDPointer tag
                      result.hasGps = true;
                      break;
                    }
                  }
                }
              }
              break;
            }
          }
          offset += segLen;
        }
      } else {
        // Check HEIC / ISO BMFF metadata box ("Exif" or "meta")
        const bytes = new Uint8Array(slice);
        const text = String.fromCharCode(...bytes.slice(0, Math.min(bytes.length, 4096)));
        if (text.includes("Exif") || text.includes("ftypheic") || text.includes("ftypmif1")) {
          result.hasExif = true;
          if (text.includes("GPS") || text.includes("©xyz")) {
            result.hasGps = true;
          }
        }
      }
    } catch {
      // Ignore malformed headers
    }
    return result;
  }

  // -----------------------------------------------------------------------
  // Pure JS STORE-Mode ZIP Builder (Zero Dependencies, <100ms)
  // -----------------------------------------------------------------------
  const CRC_TABLE = (() => {
    const table = new Uint32Array(256);
    for (let i = 0; i < 256; i++) {
      let c = i;
      for (let k = 0; k < 8; k++) {
        c = c & 1 ? 0xedb88320 ^ (c >>> 1) : c >>> 1;
      }
      table[i] = c >>> 0;
    }
    return table;
  })();

  function crc32(bytes) {
    let c = 0xffffffff;
    for (let i = 0; i < bytes.length; i++) {
      c = CRC_TABLE[(c ^ bytes[i]) & 0xff] ^ (c >>> 8);
    }
    return (c ^ 0xffffffff) >>> 0;
  }

  async function buildStoreZip(entries) {
    const encoder = new TextEncoder();
    const usedNames = new Set();
    const parts = [];
    const centralDirs = [];
    let offset = 0;

    const now = new Date();
    const dosTime =
      ((now.getHours() & 0x1f) << 11) |
      ((now.getMinutes() & 0x3f) << 5) |
      ((now.getSeconds() >> 1) & 0x1f);
    const dosDate =
      (((Math.max(1980, now.getFullYear()) - 1980) & 0x7f) << 9) |
      (((now.getMonth() + 1) & 0x0f) << 5) |
      (now.getDate() & 0x1f);

    for (const entry of entries) {
      let name = entry.name || "image.jpg";
      if (usedNames.has(name.toLowerCase())) {
        const dot = name.lastIndexOf(".");
        const base = dot > 0 ? name.slice(0, dot) : name;
        const ext = dot > 0 ? name.slice(dot) : "";
        let idx = 2;
        while (usedNames.has(`${base}-${idx}${ext}`.toLowerCase())) idx++;
        name = `${base}-${idx}${ext}`;
      }
      usedNames.add(name.toLowerCase());

      const nameBytes = encoder.encode(name);
      const dataBytes = new Uint8Array(await entry.blob.arrayBuffer());
      const crc = crc32(dataBytes);
      const size = dataBytes.length;

      const localHdr = new ArrayBuffer(30);
      const lv = new DataView(localHdr);
      lv.setUint32(0, 0x04034b50, true);
      lv.setUint16(4, 20, true);
      lv.setUint16(6, 0x0800, true);
      lv.setUint16(8, 0, true);
      lv.setUint16(10, dosTime, true);
      lv.setUint16(12, dosDate, true);
      lv.setUint32(14, crc, true);
      lv.setUint32(18, size, true);
      lv.setUint32(22, size, true);
      lv.setUint16(26, nameBytes.length, true);
      lv.setUint16(28, 0, true);

      parts.push(new Uint8Array(localHdr), nameBytes, dataBytes);

      const cdHdr = new ArrayBuffer(46);
      const cv = new DataView(cdHdr);
      cv.setUint32(0, 0x02014b50, true);
      cv.setUint16(4, 20, true);
      cv.setUint16(6, 20, true);
      cv.setUint16(8, 0x0800, true);
      cv.setUint16(10, 0, true);
      cv.setUint16(12, dosTime, true);
      cv.setUint16(14, dosDate, true);
      cv.setUint32(16, crc, true);
      cv.setUint32(20, size, true);
      cv.setUint32(24, size, true);
      cv.setUint16(28, nameBytes.length, true);
      cv.setUint16(30, 0, true);
      cv.setUint16(32, 0, true);
      cv.setUint16(34, 0, true);
      cv.setUint16(36, 0, true);
      cv.setUint32(38, 0, true);
      cv.setUint32(42, offset, true);

      centralDirs.push(new Uint8Array(cdHdr), nameBytes);
      offset += 30 + nameBytes.length + size;
    }

    let cdSize = 0;
    for (const cdPart of centralDirs) {
      parts.push(cdPart);
      cdSize += cdPart.length;
    }

    const eocd = new ArrayBuffer(22);
    const ev = new DataView(eocd);
    ev.setUint32(0, 0x06054b50, true);
    ev.setUint16(4, 0, true);
    ev.setUint16(6, 0, true);
    ev.setUint16(8, entries.length, true);
    ev.setUint16(10, entries.length, true);
    ev.setUint32(12, cdSize, true);
    ev.setUint32(16, offset, true);
    ev.setUint16(20, 0, true);
    parts.push(new Uint8Array(eocd));

    return new Blob(parts, { type: "application/zip" });
  }

  // -----------------------------------------------------------------------
  // Zero-Dependency Pure JS PDF 1.4 Multi-Image Builder (DCTDecode JPEG)
  // -----------------------------------------------------------------------
  async function buildPdfFromJpegs(pages) {
    // pages: [{ blob: Blob (JPEG), width: number, height: number }]
    const enc = new TextEncoder();
    const chunks = [];
    let byteOffset = 0;

    function pushStr(s) {
      const b = enc.encode(s);
      chunks.push(b);
      byteOffset += b.length;
    }
    function pushBytes(b) {
      chunks.push(b);
      byteOffset += b.length;
    }

    // Header with binary comment marker
    pushStr("%PDF-1.4\n%\xE2\xE3\xCF\xD3\n");

    const n = pages.length;
    // Object numbering:
    // 1: Catalog
    // 2: Pages
    // For each page i (0..n-1):
    //   imgObj  = 3 + i * 3
    //   contObj = 4 + i * 3
    //   pageObj = 5 + i * 3
    const totalObjs = 2 + n * 3;
    const offsets = new Array(totalObjs + 1).fill(0);

    // Obj 1: Catalog
    offsets[1] = byteOffset;
    pushStr("1 0 obj\n<< /Type /Catalog /Pages 2 0 R >>\nendobj\n");

    // Obj 2: Pages
    const kidsRefs = [];
    for (let i = 0; i < n; i++) {
      kidsRefs.push(`${5 + i * 3} 0 R`);
    }
    offsets[2] = byteOffset;
    pushStr(`2 0 obj\n<< /Type /Pages /Kids [${kidsRefs.join(" ")}] /Count ${n} >>\nendobj\n`);

    for (let i = 0; i < n; i++) {
      const p = pages[i];
      const imgObj = 3 + i * 3;
      const contObj = 4 + i * 3;
      const pageObj = 5 + i * 3;
      const jpegBytes = new Uint8Array(await p.blob.arrayBuffer());

      const pxW = Math.max(1, Math.round(p.width));
      const pxH = Math.max(1, Math.round(p.height));

      // Fit cleanly to A4-friendly point width (595.28pt) preserving exact aspect ratio
      const maxPtW = 595.28;
      const maxPtH = 841.89;
      let ptW = maxPtW;
      let ptH = (pxH / pxW) * ptW;
      if (ptH > maxPtH * 1.4 && pxW > pxH) {
        ptH = maxPtH;
        ptW = (pxW / pxH) * ptH;
      }
      const ptWs = ptW.toFixed(2);
      const ptHs = ptH.toFixed(2);

      // Image XObject
      offsets[imgObj] = byteOffset;
      pushStr(
        `${imgObj} 0 obj\n` +
          `<< /Type /XObject /Subtype /Image /Width ${pxW} /Height ${pxH} ` +
          `/ColorSpace /DeviceRGB /BitsPerComponent 8 /Filter /DCTDecode /Length ${jpegBytes.length} >>\n` +
          `stream\n`
      );
      pushBytes(jpegBytes);
      pushStr("\nendstream\nendobj\n");

      // Content stream drawing image full-bleed on page
      const contentStr = `q\n${ptWs} 0 0 ${ptHs} 0 0 cm\n/Im0 Do\nQ\n`;
      const contentBytes = enc.encode(contentStr);
      offsets[contObj] = byteOffset;
      pushStr(
        `${contObj} 0 obj\n<< /Length ${contentBytes.length} >>\nstream\n`
      );
      pushBytes(contentBytes);
      pushStr("endstream\nendobj\n");

      // Page object
      offsets[pageObj] = byteOffset;
      pushStr(
        `${pageObj} 0 obj\n` +
          `<< /Type /Page /Parent 2 0 R /MediaBox [0 0 ${ptWs} ${ptHs}] ` +
          `/Resources << /XObject << /Im0 ${imgObj} 0 R >> >> /Contents ${contObj} 0 R >>\n` +
          `endobj\n`
      );
    }

    // Cross-reference table
    const xrefStart = byteOffset;
    pushStr(`xref\n0 ${totalObjs + 1}\n`);
    pushStr("0000000000 65535 f \n");
    for (let id = 1; id <= totalObjs; id++) {
      pushStr(`${String(offsets[id]).padStart(10, "0")} 00000 n \n`);
    }

    // Trailer
    pushStr(
      `trailer\n<< /Size ${totalObjs + 1} /Root 1 0 R >>\nstartxref\n${xrefStart}\n%%EOF\n`
    );

    return new Blob(chunks, { type: "application/pdf" });
  }

  // -----------------------------------------------------------------------
  // HEIC Detection & Lazy-Load Decoder
  // -----------------------------------------------------------------------
  async function isHeicFile(file) {
    const name = (file.name || "").toLowerCase();
    const type = (file.type || "").toLowerCase();
    if (name.endsWith(".heic") || name.endsWith(".heif") || type.includes("heic") || type.includes("heif")) {
      return true;
    }
    try {
      const slice = await file.slice(0, 16).arrayBuffer();
      const bytes = new Uint8Array(slice);
      if (bytes.length >= 12) {
        const box = String.fromCharCode(...bytes.slice(4, 12));
        if (
          box === "ftypheic" ||
          box === "ftypheix" ||
          box === "ftyphevc" ||
          box === "ftypmif1" ||
          box === "ftypmsf1"
        ) {
          return true;
        }
      }
    } catch {
      // ignore
    }
    return false;
  }

  function loadScript(src) {
    return new Promise((resolve, reject) => {
      const s = document.createElement("script");
      s.src = src;
      s.async = true;
      s.onload = () => resolve();
      s.onerror = () => reject(new Error(`Failed to load ${src}`));
      document.head.appendChild(s);
    });
  }

  async function ensureHeicDecoder() {
    if (typeof window.heic2any === "function") return window.heic2any;
    if (!heicLibPromise) {
      heicLibPromise = (async () => {
        try {
          await loadScript("/static/vendor/heic2any.min.js");
          if (typeof window.heic2any === "function") return window.heic2any;
        } catch {
          // fallback to CDN
        }
        await loadScript("https://cdn.jsdelivr.net/npm/heic2any@0.0.4/dist/heic2any.min.js");
        if (typeof window.heic2any !== "function") {
          throw new Error("HEIC decoder failed to initialize");
        }
        return window.heic2any;
      })().catch((err) => {
        heicLibPromise = null;
        throw err;
      });
    }
    return heicLibPromise;
  }

  async function decodeToBitmap(file, onStatus) {
    const heic = await isHeicFile(file);
    try {
      if (typeof createImageBitmap === "function") {
        const bmp = await createImageBitmap(file, { imageOrientation: "from-image" });
        if (bmp && bmp.width > 0 && bmp.height > 0) {
          return { bitmap: bmp, isHtmlImg: false };
        }
      }
    } catch {
      // fallback
    }

    if (heic) {
      if (onStatus) onStatus("Decoding HEIC...");
      const convertedBlob = await new Promise((resolve, reject) => {
        heicSerialChain = heicSerialChain
          .then(async () => {
            const heic2any = await ensureHeicDecoder();
            const res = await heic2any({
              blob: file,
              toType: "image/jpeg",
              quality: 0.94,
            });
            return Array.isArray(res) ? res[0] : res;
          })
          .then(resolve, reject);
      });

      if (typeof createImageBitmap === "function") {
        const bmp = await createImageBitmap(convertedBlob, { imageOrientation: "from-image" });
        return { bitmap: bmp, isHtmlImg: false };
      }
      const img = await blobToHtmlImage(convertedBlob);
      return { bitmap: img, isHtmlImg: true };
    }

    const img = await blobToHtmlImage(file);
    return { bitmap: img, isHtmlImg: true };
  }

  function blobToHtmlImage(blob) {
    return new Promise((resolve, reject) => {
      const url = URL.createObjectURL(blob);
      const img = new Image();
      img.onload = () => {
        URL.revokeObjectURL(url);
        resolve(img);
      };
      img.onerror = () => {
        URL.revokeObjectURL(url);
        reject(new Error("Unsupported or corrupted image file"));
      };
      img.src = url;
    });
  }

  // -----------------------------------------------------------------------
  // Geometry, Watermark & Exact KB Canvas Pipeline
  // -----------------------------------------------------------------------
  function checkWebpSupport() {
    if (webpEncodeSupported !== null) return webpEncodeSupported;
    try {
      const c = document.createElement("canvas");
      c.width = 2;
      c.height = 2;
      webpEncodeSupported = c.toDataURL("image/webp").startsWith("data:image/webp");
      c.width = 0;
      c.height = 0;
    } catch {
      webpEncodeSupported = false;
    }
    return webpEncodeSupported;
  }

  function resolveTargetGeometry(origW, origH, settings) {
    const presetKey = settings.resizePreset || "original";
    let targetW = origW;
    let targetH = origH;
    let lockedExact = false;

    if (presetKey === "custom" && settings.exactW > 0 && settings.exactH > 0) {
      targetW = settings.exactW;
      targetH = settings.exactH;
      lockedExact = true;
    } else if (presetKey !== "original" && RESIZE_PRESETS[presetKey]) {
      const p = RESIZE_PRESETS[presetKey];
      if (p.w > 0 && p.h > 0) {
        targetW = p.w;
        targetH = p.h;
        lockedExact = true;
      } else if (p.aspect > 0) {
        const srcAspect = origW / origH;
        if (settings.cropMode === "fit") {
          if (srcAspect > p.aspect) {
            targetW = origW;
            targetH = Math.round(origW / p.aspect);
          } else {
            targetH = origH;
            targetW = Math.round(origH * p.aspect);
          }
        } else {
          // Center crop without upscaling
          if (srcAspect > p.aspect) {
            targetH = origH;
            targetW = Math.round(origH * p.aspect);
          } else {
            targetW = origW;
            targetH = Math.round(origW / p.aspect);
          }
        }
      }
    }

    // Apply Max Width cap only when exact pixel dimensions are not locked
    if (!lockedExact && settings.maxWidth > 0 && targetW > settings.maxWidth) {
      const ratio = settings.maxWidth / targetW;
      targetW = Math.round(targetW * ratio);
      targetH = Math.max(1, Math.round(targetH * ratio));
    }

    return {
      width: Math.max(1, targetW),
      height: Math.max(1, targetH),
      lockedExact,
    };
  }

  function applyWatermarkToCtx(ctx, w, h, settings) {
    const mode = settings.wmMode || "off";
    if (mode === "off") return;

    const alpha = Math.min(1, Math.max(0.05, (settings.wmOpacity || 35) / 100));
    const scalePct = Math.min(50, Math.max(10, settings.wmScale || 24));

    ctx.save();
    ctx.globalAlpha = alpha;

    if (mode === "logo" && state.isPro && settings.wmLogoImg) {
      const img = settings.wmLogoImg;
      const logoW = Math.max(32, Math.round(w * (scalePct / 100)));
      const logoH = Math.round((img.height / img.width) * logoW);
      const pad = Math.max(12, Math.round(Math.min(w, h) * 0.03));
      ctx.drawImage(img, w - logoW - pad, h - logoH - pad, logoW, logoH);
      ctx.restore();
      return;
    }

    const text = (settings.wmText || "").trim();
    if (!text) {
      ctx.restore();
      return;
    }

    const baseFont = Math.max(13, Math.round(Math.min(w, h) * (scalePct / 450)));
    ctx.font = `600 ${baseFont}px -apple-system, BlinkMacSystemFont, "SF Pro Display", "Segoe UI", sans-serif`;
    ctx.fillStyle = "#FFFFFF";
    ctx.shadowColor = "rgba(0, 0, 0, 0.55)";
    ctx.shadowBlur = Math.max(3, Math.round(baseFont * 0.25));
    ctx.shadowOffsetX = 1;
    ctx.shadowOffsetY = 1;

    if (mode === "tiled" && state.isPro) {
      ctx.textAlign = "center";
      ctx.textBaseline = "middle";
      const metrics = ctx.measureText(text);
      const stepX = Math.max(metrics.width + baseFont * 3.2, w * 0.28);
      const stepY = Math.max(baseFont * 4.5, h * 0.22);
      ctx.translate(w / 2, h / 2);
      ctx.rotate(-Math.PI / 6); // -30 deg diagonal
      const diag = Math.hypot(w, h);
      for (let y = -diag; y <= diag; y += stepY) {
        for (let x = -diag; x <= diag; x += stepX) {
          ctx.fillText(text, x, y);
        }
      }
    } else {
      // Corner Text (Free)
      const pad = Math.max(14, Math.round(Math.min(w, h) * 0.03));
      ctx.textAlign = "right";
      ctx.textBaseline = "bottom";
      ctx.fillText(text, w - pad, h - pad);
    }

    ctx.restore();
  }

  function renderFramedCanvas(source, origW, origH, targetW, targetH, mime, bgColor, cropMode, settings) {
    const canvas = document.createElement("canvas");
    canvas.width = Math.max(1, Math.round(targetW));
    canvas.height = Math.max(1, Math.round(targetH));
    const ctx = canvas.getContext("2d", { alpha: mime === "image/webp" || mime === "image/png" });
    ctx.imageSmoothingEnabled = true;
    ctx.imageSmoothingQuality = "high";

    if (mime === "image/jpeg" || (bgColor && bgColor !== "transparent")) {
      ctx.fillStyle = bgColor === "transparent" ? "#FFFFFF" : bgColor || "#FFFFFF";
      ctx.fillRect(0, 0, canvas.width, canvas.height);
    }

    const srcRatio = origW / origH;
    const dstRatio = canvas.width / canvas.height;

    if (Math.abs(srcRatio - dstRatio) < 0.002) {
      ctx.drawImage(source, 0, 0, canvas.width, canvas.height);
    } else if (cropMode === "fit") {
      // Contain inside canvas with clean margins
      let drawW = canvas.width;
      let drawH = canvas.height;
      if (srcRatio > dstRatio) {
        drawH = canvas.width / srcRatio;
      } else {
        drawW = canvas.height * srcRatio;
      }
      const dx = (canvas.width - drawW) / 2;
      const dy = (canvas.height - drawH) / 2;
      ctx.drawImage(source, dx, dy, drawW, drawH);
    } else {
      // Smart Center Crop (Cover)
      let sx = 0;
      let sy = 0;
      let sw = origW;
      let sh = origH;
      if (srcRatio > dstRatio) {
        sw = origH * dstRatio;
        sx = (origW - sw) / 2;
      } else {
        sh = origW / dstRatio;
        sy = (origH - sh) / 2;
      }
      ctx.drawImage(source, sx, sy, sw, sh, 0, 0, canvas.width, canvas.height);
    }

    if (settings) {
      applyWatermarkToCtx(ctx, canvas.width, canvas.height, settings);
    }
    return canvas;
  }

  function canvasToBlob(canvas, mime, quality) {
    return new Promise((resolve, reject) => {
      canvas.toBlob(
        (blob) => {
          if (blob) resolve(blob);
          else reject(new Error("Browser failed to encode image"));
        },
        mime,
        quality
      );
    });
  }

  function releaseCanvas(canvas) {
    if (!canvas) return;
    canvas.width = 0;
    canvas.height = 0;
  }

  async function generateThumbnailUrl(source, srcW, srcH) {
    const maxDim = 140;
    const scale = Math.min(1, maxDim / Math.max(srcW, srcH));
    const w = Math.max(1, Math.round(srcW * scale));
    const h = Math.max(1, Math.round(srcH * scale));
    const c = renderFramedCanvas(source, srcW, srcH, w, h, "image/jpeg", "#FFFFFF", "crop", null);
    try {
      const blob = await canvasToBlob(c, "image/jpeg", 0.72);
      return URL.createObjectURL(blob);
    } finally {
      releaseCanvas(c);
    }
  }

  async function binarySearchQuality(canvas, mime, targetBytes, minQ, maxQ, maxIter) {
    let low = minQ;
    let high = maxQ;
    let bestBlob = null;

    for (let i = 0; i < maxIter; i++) {
      const mid = (low + high) / 2;
      const blob = await canvasToBlob(canvas, mime, mid);
      if (blob.size <= targetBytes) {
        bestBlob = blob;
        low = mid;
        if (blob.size >= targetBytes * 0.94) break;
      } else {
        high = mid;
      }
    }
    return bestBlob;
  }

  async function compressSingleImage(item, indexInList, settings, onStatus) {
    let decoded = null;
    let workCanvas = null;

    try {
      if (!item.exifChecked) {
        const exifInfo = await inspectExifHeader(item.file);
        item.hasExif = exifInfo.hasExif;
        item.hasGps = exifInfo.hasGps;
        item.exifChecked = true;
      }

      decoded = await decodeToBitmap(item.file, onStatus);
      const src = decoded.bitmap;
      const origW = src.width || src.naturalWidth;
      const origH = src.height || src.naturalHeight;
      item.origDims = `${origW}×${origH}`;

      if (!item.thumbUrl) {
        item.thumbUrl = await generateThumbnailUrl(src, origW, origH);
      }

      if (onStatus) onStatus("Processing...");

      const isPdfMode = settings.format === "pdf";
      let outFormat = isPdfMode
        ? "jpg"
        : settings.format === "webp"
          ? "webp"
          : settings.format === "png"
            ? "png"
            : "jpg";
      if (outFormat === "webp" && !checkWebpSupport()) {
        outFormat = "jpg";
      }
      const mime =
        outFormat === "webp"
          ? "image/webp"
          : outFormat === "png"
            ? "image/png"
            : "image/jpeg";
      const bgColor =
        outFormat === "webp" || outFormat === "png"
          ? "transparent"
          : settings.bgColor || "#FFFFFF";

      const geom = resolveTargetGeometry(origW, origH, settings);
      let curW = geom.width;
      let curH = geom.height;
      const lockedExact = geom.lockedExact;

      let finalBlob = null;

      if (outFormat === "png") {
        // Lossless PNG export: preserves alpha transparency, resize/crop, and watermark
        workCanvas = renderFramedCanvas(src, origW, origH, curW, curH, mime, bgColor, settings.cropMode, settings);
        finalBlob = await canvasToBlob(workCanvas, "image/png");
      } else if (settings.mode === "quality") {
        workCanvas = renderFramedCanvas(src, origW, origH, curW, curH, mime, bgColor, settings.cropMode, settings);
        const q = Math.min(0.95, Math.max(0.1, settings.quality / 100));
        finalBlob = await canvasToBlob(workCanvas, mime, q);
      } else {
        const targetBytes = Math.max(4096, Math.floor(settings.targetKB * 1024 * 0.98));
        workCanvas = renderFramedCanvas(src, origW, origH, curW, curH, mime, bgColor, settings.cropMode, settings);

        const highBlob = await canvasToBlob(workCanvas, mime, 0.92);
        if (highBlob.size <= targetBytes) {
          finalBlob = highBlob;
        } else {
          const floorQ = lockedExact ? 0.12 : 0.35;
          const floorBlob = await canvasToBlob(workCanvas, mime, floorQ);
          if (floorBlob.size <= targetBytes) {
            const searched = await binarySearchQuality(workCanvas, mime, targetBytes, floorQ, 0.92, 6);
            finalBlob = searched || floorBlob;
          } else if (lockedExact) {
            // Strict pixel dimensions locked (e.g. 600x600 passport): never alter dimensions
            const minBlob = await canvasToBlob(workCanvas, mime, 0.08);
            finalBlob = minBlob;
          } else {
            // Area square-root downscale fallback
            let lastSize = floorBlob.size;
            for (let pass = 0; pass < 3; pass++) {
              const scale = Math.min(0.9, Math.max(0.18, Math.sqrt(targetBytes / lastSize) * 0.92));
              curW = Math.max(64, Math.round(curW * scale));
              curH = Math.max(64, Math.round(curH * scale));
              releaseCanvas(workCanvas);
              workCanvas = renderFramedCanvas(src, origW, origH, curW, curH, mime, bgColor, settings.cropMode, settings);

              const testFloor = await canvasToBlob(workCanvas, mime, 0.35);
              if (testFloor.size <= targetBytes) {
                const searched = await binarySearchQuality(workCanvas, mime, targetBytes, 0.35, 0.88, 6);
                finalBlob = searched || testFloor;
                break;
              }
              lastSize = testFloor.size;
            }
            if (!finalBlob) {
              const searched = await binarySearchQuality(workCanvas, mime, targetBytes, 0.12, 0.35, 5);
              finalBlob = searched || (await canvasToBlob(workCanvas, mime, 0.12));
            }
          }
        }
      }

      item.outWidth = curW;
      item.outHeight = curH;
      item.outDims = `${curW}×${curH}`;
      item.outBlob = finalBlob;
      item.outSize = finalBlob.size;
      item.outName = computeOutputName(item, indexInList, outFormat);
      if (item.outUrl) URL.revokeObjectURL(item.outUrl);
      item.outUrl = URL.createObjectURL(finalBlob);
      item.status = "done";
      item.error = "";
    } catch (err) {
      item.status = "error";
      item.error = err && err.message ? err.message : "Failed to process";
    } finally {
      releaseCanvas(workCanvas);
      if (decoded && !decoded.isHtmlImg && decoded.bitmap && typeof decoded.bitmap.close === "function") {
        try {
          decoded.bitmap.close();
        } catch {
          // ignore
        }
      }
    }
  }

  // -----------------------------------------------------------------------
  // Concurrency Pool Runner + Telemetry
  // -----------------------------------------------------------------------
  async function runQueue(itemsToProcess) {
    if (!itemsToProcess.length) return;
    const myRun = ++state.runToken;
    state.isProcessing = true;
    const snapshotSettings = { ...state.settings };

    let nextIdx = 0;
    let completedInRun = 0;
    let succeededInRun = 0;
    const totalInRun = itemsToProcess.length;

    updateSummaryAndProgress();

    async function worker() {
      while (nextIdx < totalInRun && myRun === state.runToken) {
        const item = itemsToProcess[nextIdx++];
        if (!item) break;
        const globalIdx = state.items.indexOf(item);
        item.status = "processing";
        item.statusText = "Preparing...";
        renderItemRow(item, globalIdx);

        await compressSingleImage(item, Math.max(0, globalIdx), snapshotSettings, (txt) => {
          item.statusText = txt;
          renderItemRow(item, globalIdx);
        });

        completedInRun++;
        if (item.status === "done") {
          succeededInRun++;
          if (!item.countedInDaily) {
            item.countedInDaily = true;
            addDailyUsage(1, 0);
          }
        }
        renderItemRow(item, state.items.indexOf(item));
        updateSummaryAndProgress();
      }
    }

    const workers = [];
    const poolSize = Math.min(CONCURRENCY, totalInRun);
    for (let i = 0; i < poolSize; i++) {
      workers.push(worker());
    }
    await Promise.all(workers);

    if (myRun === state.runToken) {
      state.isProcessing = false;
      updateSummaryAndProgress();
      if (succeededInRun > 0) {
        sendAnonymousStatsBeacon(succeededInRun, snapshotSettings.mode === "exact_kb" && snapshotSettings.format !== "png");
      }
    }
  }

  function sendAnonymousStatsBeacon(count, isExactKB) {
    try {
      const payload = JSON.stringify({
        count,
        page_path: window.location.pathname || "/",
        exact_kb: Boolean(isExactKB),
      });
      if (navigator.sendBeacon) {
        navigator.sendBeacon("/api/stats/track", new Blob([payload], { type: "application/json" }));
      } else {
        fetch("/api/stats/track", {
          method: "POST",
          body: payload,
          headers: { "Content-Type": "application/json" },
          keepalive: true,
        }).catch(() => {});
      }
    } catch {
      // ignore
    }
  }

  // -----------------------------------------------------------------------
  // File Ingestion & Free/Pro Gates
  // -----------------------------------------------------------------------
  function currentActiveLimit() {
    return state.settings.format === "pdf" ? state.freePdfLimit : state.freeLimit;
  }

  function handleIncomingFiles(fileList) {
    const rawFiles = Array.from(fileList || []).filter((f) => {
      if (!f || f.size === 0) return false;
      const n = (f.name || "").toLowerCase();
      return (
        (f.type && f.type.startsWith("image/")) ||
        /\.(jpe?g|png|webp|heic|heif|bmp|gif|avif)$/i.test(n)
      );
    });

    if (!rawFiles.length) {
      showToast("Please drop valid image files (JPG, PNG, WebP, or HEIC).");
      return;
    }

    if (!state.isPro) {
      const isPdf = state.settings.format === "pdf";
      const activeCount = state.items.length;
      const rem = getDailyRemaining();

      if (isPdf) {
        const pdfBatchSpace = Math.max(0, state.freePdfLimit - activeCount);
        const pdfDailySpace = Math.max(0, rem.pdfLeft - activeCount);
        const maxAllowedAdd = Math.min(pdfBatchSpace, pdfDailySpace, rem.imgLeft);

        if (rem.pdfLeft <= 0 || activeCount + rawFiles.length > rem.pdfLeft) {
          state.pendingOverflowFiles = rawFiles;
          openProModal("pdf_daily_limit", {
            droppedCount: rawFiles.length,
            remainingToday: maxAllowedAdd,
            pdfLeft: rem.pdfLeft,
          });
          return;
        }
        if (activeCount + rawFiles.length > state.freePdfLimit) {
          state.pendingOverflowFiles = rawFiles;
          openProModal("pdf_limit", {
            droppedCount: rawFiles.length,
            existingCount: activeCount,
            maxFreeSlice: maxAllowedAdd,
          });
          return;
        }
        if (rem.imgLeft <= 0 || rawFiles.length > rem.imgLeft) {
          state.pendingOverflowFiles = rawFiles;
          openProModal("daily_limit", {
            droppedCount: rawFiles.length,
            remainingToday: maxAllowedAdd,
            imgLeft: rem.imgLeft,
          });
          return;
        }
      } else {
        const batchSpace = Math.max(0, state.freeLimit - activeCount);
        const maxAllowedAdd = Math.min(batchSpace, rem.imgLeft);

        if (rem.imgLeft <= 0 || rawFiles.length > rem.imgLeft) {
          state.pendingOverflowFiles = rawFiles;
          openProModal("daily_limit", {
            droppedCount: rawFiles.length,
            remainingToday: maxAllowedAdd,
            imgLeft: rem.imgLeft,
          });
          return;
        }
        if (activeCount + rawFiles.length > state.freeLimit) {
          state.pendingOverflowFiles = rawFiles;
          openProModal("batch_limit", {
            droppedCount: rawFiles.length,
            existingCount: activeCount,
            maxFreeSlice: maxAllowedAdd,
          });
          return;
        }
      }
    }

    enqueueFiles(rawFiles);
  }

  function enqueueFiles(files) {
    const newItems = files.map((file) => ({
      id: itemIdSeq++,
      file,
      name: file.name || `photo-${itemIdSeq}.jpg`,
      origSize: file.size,
      status: "queued",
      statusText: "Queued",
      error: "",
      outBlob: null,
      outSize: 0,
      outName: "",
      outWidth: 0,
      outHeight: 0,
      origDims: "",
      outDims: "",
      thumbUrl: "",
      outUrl: "",
      exifChecked: false,
      hasExif: false,
      hasGps: false,
      countedInDaily: false,
    }));

    state.items.push(...newItems);
    renderQueueContainer();
    runQueue(newItems);
  }

  function clearAllItems() {
    state.runToken++;
    state.isProcessing = false;
    for (const item of state.items) {
      if (item.thumbUrl) URL.revokeObjectURL(item.thumbUrl);
      if (item.outUrl) URL.revokeObjectURL(item.outUrl);
    }
    state.items = [];
    renderQueueContainer();
    updateProBadgesUI();
  }

  function removeItem(id) {
    const idx = state.items.findIndex((i) => i.id === id);
    if (idx === -1) return;
    const [item] = state.items.splice(idx, 1);
    if (item.thumbUrl) URL.revokeObjectURL(item.thumbUrl);
    if (item.outUrl) URL.revokeObjectURL(item.outUrl);
    renderQueueContainer();
  }

  function moveItem(id, delta) {
    const idx = state.items.findIndex((i) => i.id === id);
    const target = idx + delta;
    if (idx === -1 || target < 0 || target >= state.items.length) return;
    const [item] = state.items.splice(idx, 1);
    state.items.splice(target, 0, item);
    renderQueueContainer();
  }

  function reprocessAll() {
    if (!state.items.length) return;
    for (const item of state.items) {
      item.status = "queued";
      item.statusText = "Queued";
      item.error = "";
    }
    renderQueueContainer();
    runQueue([...state.items]);
  }

  // -----------------------------------------------------------------------
  // Downloads (Single, STORE ZIP, and Multi-Page PDF)
  // -----------------------------------------------------------------------
  function downloadSingle(id) {
    const item = state.items.find((i) => i.id === id);
    if (!item || !item.outUrl) return;
    const a = document.createElement("a");
    a.href = item.outUrl;
    a.download = item.outName || item.name;
    document.body.appendChild(a);
    a.click();
    a.remove();
  }

  async function downloadBatchOutput() {
    const doneItems = state.items.filter((i) => i.status === "done" && i.outBlob);
    if (!doneItems.length) return;

    // PDF Merge Mode
    if (state.settings.format === "pdf") {
      if (!state.isPro) {
        const rem = getDailyRemaining();
        const maxSlice = Math.min(state.freePdfLimit, rem.pdfLeft);
        if (rem.pdfLeft <= 0 || doneItems.length > rem.pdfLeft) {
          openProModal("pdf_daily_limit", {
            droppedCount: doneItems.length,
            remainingToday: maxSlice,
            pdfLeft: rem.pdfLeft,
            fromDownload: true,
          });
          return;
        }
        if (doneItems.length > state.freePdfLimit) {
          openProModal("pdf_limit", {
            droppedCount: doneItems.length,
            existingCount: 0,
            maxFreeSlice: maxSlice,
            fromDownload: true,
          });
          return;
        }
      }
      await exportMergedPdf(doneItems);
      return;
    }

    if (doneItems.length === 1) {
      downloadSingle(doneItems[0].id);
      return;
    }

    const btn = $("ksDownloadAllBtn");
    const origText = btn ? btn.textContent : "";
    if (btn) {
      btn.disabled = true;
      btn.textContent = "Packaging ZIP...";
    }
    try {
      const zipBlob = await buildStoreZip(
        doneItems.map((i, idx) => ({
          name: computeOutputName(i, idx, state.settings.format === "webp" ? "webp" : state.settings.format === "png" ? "png" : "jpg"),
          blob: i.outBlob,
        }))
      );
      const url = URL.createObjectURL(zipBlob);
      const a = document.createElement("a");
      a.href = url;
      a.download = `kilosnap-${doneItems.length}-images.zip`;
      document.body.appendChild(a);
      a.click();
      a.remove();
      setTimeout(() => URL.revokeObjectURL(url), 5000);
      showToast(`Downloaded ${doneItems.length} images as ZIP`);
    } catch {
      showToast("Failed to package ZIP archive.");
    } finally {
      if (btn) {
        btn.disabled = false;
        btn.textContent = origText;
      }
    }
  }

  async function exportMergedPdf(doneItems) {
    const btn = $("ksDownloadAllBtn");
    const origText = btn ? btn.textContent : "";
    if (btn) {
      btn.disabled = true;
      btn.textContent = "Building PDF...";
    }
    try {
      const pdfBlob = await buildPdfFromJpegs(
        doneItems.map((i) => ({
          blob: i.outBlob,
          width: i.outWidth || 1000,
          height: i.outHeight || 1000,
        }))
      );
      const url = URL.createObjectURL(pdfBlob);
      const a = document.createElement("a");
      a.href = url;
      const prefix = state.isPro && state.settings.renameEnabled && state.settings.renamePrefix
        ? state.settings.renamePrefix.replace(/[-_]+$/, "")
        : `kilosnap-${doneItems.length}-pages`;
      a.download = `${prefix}.pdf`;
      document.body.appendChild(a);
      a.click();
      a.remove();
      setTimeout(() => URL.revokeObjectURL(url), 5000);
      addDailyUsage(0, doneItems.length);
      showToast(`Merged ${doneItems.length} pages into PDF (${formatBytes(pdfBlob.size)})`);
    } catch {
      showToast("Failed to build PDF document.");
    } finally {
      if (btn) {
        btn.disabled = false;
        btn.textContent = origText;
      }
    }
  }

  // -----------------------------------------------------------------------
  // UI Rendering
  // -----------------------------------------------------------------------
  function renderQueueContainer() {
    const section = $("ksQueueSection");
    const list = $("ksQueueList");
    if (!section || !list) return;

    if (!state.items.length) {
      section.classList.add("hidden");
      list.innerHTML = "";
      return;
    }

    section.classList.remove("hidden");
    list.innerHTML = state.items.map((item, idx) => buildItemRowHtml(item, idx)).join("");
    updateSummaryAndProgress();
  }

  function buildItemRowHtml(item, idx) {
    const isPdf = state.settings.format === "pdf";
    let statusBadge = `<span class="ks-pill ks-pill-muted">${escapeHtml(item.statusText || "Queued")}</span>`;
    let sizeHtml = `<span class="ks-size-orig">${formatBytes(item.origSize)}</span>`;
    let actionHtml = "";
    let privacyBadge = "";

    if (item.status === "processing") {
      statusBadge = `<span class="ks-pill ks-pill-blue"><span class="ks-spin"></span>${escapeHtml(item.statusText || "Working...")}</span>`;
    } else if (item.status === "error") {
      statusBadge = `<span class="ks-pill ks-pill-red" title="${escapeHtml(item.error)}">Error</span>`;
    } else if (item.status === "done") {
      const diff = item.origSize - item.outSize;
      const pct = item.origSize > 0 ? Math.round((diff / item.origSize) * 100) : 0;
      const pctLabel = pct >= 0 ? `−${pct}%` : `+${Math.abs(pct)}%`;
      const pctCls = pct >= 0 ? "ks-pill-green" : "ks-pill-muted";
      statusBadge = `<span class="ks-pill ${pctCls}">${pctLabel}</span>`;
      sizeHtml = `
        <span class="ks-size-orig">${formatBytes(item.origSize)}</span>
        <span class="ks-arrow">→</span>
        <strong class="ks-size-out">${formatBytes(item.outSize)}</strong>
      `;
      if (item.hasGps) {
        privacyBadge = `<span class="ks-shield-tag is-gps" title="GPS location & camera EXIF permanently stripped">GPS + EXIF Stripped</span>`;
      } else if (item.hasExif) {
        privacyBadge = `<span class="ks-shield-tag" title="Camera EXIF metadata stripped">EXIF Stripped</span>`;
      }
      if (!isPdf) {
        actionHtml = `<button class="ks-icon-btn" data-action="download" data-id="${item.id}" type="button">Download</button>`;
      }
    }

    const reorderHtml = isPdf
      ? `<div class="ks-order-btns">
           <span class="ks-page-num">P${idx + 1}</span>
           <button class="ks-mini-btn" data-action="up" data-id="${item.id}" type="button" ${idx === 0 ? "disabled" : ""} title="Move page up">↑</button>
           <button class="ks-mini-btn" data-action="down" data-id="${item.id}" type="button" ${idx === state.items.length - 1 ? "disabled" : ""} title="Move page down">↓</button>
         </div>`
      : "";

    const thumbHtml = item.thumbUrl
      ? `<img src="${item.thumbUrl}" alt="" class="ks-thumb" />`
      : `<div class="ks-thumb ks-thumb-ph">IMG</div>`;

    const dimsText =
      item.origDims && item.outDims && item.origDims !== item.outDims
        ? `${item.origDims} → ${item.outDims}`
        : item.outDims || item.origDims || "";

    return `
      <div class="ks-item" id="ks-item-${item.id}">
        <div class="ks-item-left">
          ${reorderHtml}
          ${thumbHtml}
          <div class="ks-item-meta">
            <div class="ks-item-name" title="${escapeHtml(item.outName || item.name)}">${escapeHtml(item.outName || item.name)}</div>
            <div class="ks-item-sub">
              ${sizeHtml}
              ${dimsText ? `<span class="ks-dot-sep">•</span><span>${escapeHtml(dimsText)}</span>` : ""}
              ${privacyBadge}
              ${item.error ? `<span class="ks-dot-sep">•</span><span style="color:#d70015;">${escapeHtml(item.error)}</span>` : ""}
            </div>
          </div>
        </div>
        <div class="ks-item-right">
          ${statusBadge}
          ${actionHtml}
          <button class="ks-remove-btn" data-action="remove" data-id="${item.id}" type="button" aria-label="Remove">×</button>
        </div>
      </div>
    `;
  }

  function renderItemRow(item, idx) {
    const el = document.getElementById(`ks-item-${item.id}`);
    if (!el) return;
    const realIdx = idx >= 0 ? idx : state.items.indexOf(item);
    el.outerHTML = buildItemRowHtml(item, Math.max(0, realIdx));
  }

  function updateSummaryAndProgress() {
    const total = state.items.length;
    const doneItems = state.items.filter((i) => i.status === "done");
    const finishedCount = state.items.filter((i) => i.status === "done" || i.status === "error").length;

    const pct = total > 0 ? Math.round((finishedCount / total) * 100) : 0;
    const bar = $("ksProgressBar");
    if (bar) bar.style.width = `${pct}%`;

    const origSum = doneItems.reduce((acc, i) => acc + i.origSize, 0);
    const outSum = doneItems.reduce((acc, i) => acc + i.outSize, 0);
    const savedBytes = Math.max(0, origSum - outSum);
    const savedPct = origSum > 0 ? Math.round((savedBytes / origSum) * 100) : 0;
    const isPdf = state.settings.format === "pdf";

    const statusEl = $("ksBatchSummary");
    if (statusEl) {
      if (state.isProcessing) {
        statusEl.innerHTML = `Processing locally: <strong>${finishedCount} / ${total}</strong> (${CONCURRENCY}× parallel on-device)`;
      } else if (doneItems.length > 0 && isPdf) {
        statusEl.innerHTML = `<strong>${doneItems.length} PDF page${doneItems.length > 1 ? "s" : ""}</strong> ready · Est. PDF size: <strong>~${formatBytes(outSum + doneItems.length * 420)}</strong> <span class="ks-pill ks-pill-green" style="margin-left:6px;">Saved ${savedPct}%</span>`;
      } else if (doneItems.length > 0) {
        statusEl.innerHTML = `<strong>${doneItems.length}</strong> ready · ${formatBytes(origSum)} → <strong>${formatBytes(outSum)}</strong> <span class="ks-pill ks-pill-green" style="margin-left:6px;">Saved ${savedPct}% (${formatBytes(savedBytes)})</span>`;
      } else {
        statusEl.textContent = `${total} file${total > 1 ? "s" : ""} queued`;
      }
    }

    const dlBtn = $("ksDownloadAllBtn");
    if (dlBtn) {
      dlBtn.disabled = doneItems.length === 0 || state.isProcessing;
      if (isPdf) {
        dlBtn.textContent = `Merge & Download .PDF (${doneItems.length}p)`;
      } else {
        dlBtn.textContent =
          doneItems.length <= 1 ? "Download Image" : `Download All (${doneItems.length}) .ZIP`;
      }
    }
  }

  // -----------------------------------------------------------------------
  // Settings & Collapsible "More Tools" Drawer Sync
  // -----------------------------------------------------------------------
  function getActiveToolTags() {
    const tags = [];
    if (state.settings.resizePreset !== "original") tags.push("Resize");
    if (state.settings.wmMode !== "off") tags.push("Watermark");
    if (state.isPro && state.settings.renameEnabled) tags.push("Rename");
    return tags;
  }

  function syncSettingsUI() {
    const isExact = state.settings.mode === "exact_kb";
    const isWebp = state.settings.format === "webp";
    const isPng = state.settings.format === "png";

    document.querySelectorAll("[data-mode-btn]").forEach((btn) => {
      btn.classList.toggle("active", btn.dataset.modeBtn === state.settings.mode);
    });
    $("ksModeGroup").classList.toggle("hidden", isPng);
    $("ksExactGroup").classList.toggle("hidden", isPng || !isExact);
    $("ksQualityGroup").classList.toggle("hidden", isPng || isExact);
    $("ksLosslessHint").classList.toggle("hidden", !isPng);

    $("ksTargetKb").value = state.settings.targetKB;
    document.querySelectorAll("[data-kb-chip]").forEach((chip) => {
      chip.classList.toggle("active", Number(chip.dataset.kbChip) === Number(state.settings.targetKB));
    });

    $("ksQualitySlider").value = state.settings.quality;
    $("ksQualityVal").textContent = `${state.settings.quality}%`;

    document.querySelectorAll("[data-fmt-btn]").forEach((btn) => {
      btn.classList.toggle("active", btn.dataset.fmtBtn === state.settings.format);
    });

    $("ksBgGroup").classList.toggle("hidden", isWebp || isPng);
    $("ksAlphaHint").classList.toggle("hidden", !isWebp);
    document.querySelectorAll("[data-bg-btn]").forEach((btn) => {
      btn.classList.toggle("active", btn.dataset.bgBtn === state.settings.bgColor);
    });

    // Drawer visibility & tabs
    const drawer = $("ksMoreDrawer");
    const toggleBtn = $("ksMoreToolsBtn");
    drawer.classList.toggle("hidden", !state.drawerOpen);
    toggleBtn.classList.toggle("active", state.drawerOpen);

    const activeTags = getActiveToolTags();
    const badgeEl = $("ksMoreActiveBadge");
    if (activeTags.length) {
      badgeEl.textContent = activeTags.join(" · ");
      badgeEl.classList.remove("hidden");
    } else {
      badgeEl.classList.add("hidden");
    }

    document.querySelectorAll("[data-drawer-tab]").forEach((t) => {
      t.classList.toggle("active", t.dataset.drawerTab === state.activeDrawerTab);
    });
    document.querySelectorAll("[data-drawer-panel]").forEach((p) => {
      p.classList.toggle("hidden", p.dataset.drawerPanel !== state.activeDrawerTab);
    });

    // Resize panel sync
    document.querySelectorAll("[data-resize-preset]").forEach((b) => {
      b.classList.toggle("active", b.dataset.resizePreset === state.settings.resizePreset);
    });
    const showCustomDims = state.settings.resizePreset === "custom" || state.settings.resizePreset === "600x600" || state.settings.resizePreset === "1080x1350";
    $("ksCustomDimsRow").classList.toggle("hidden", !showCustomDims);
    if (state.settings.exactW) $("ksExactW").value = state.settings.exactW;
    if (state.settings.exactH) $("ksExactH").value = state.settings.exactH;

    document.querySelectorAll("[data-crop-mode]").forEach((b) => {
      b.classList.toggle("active", b.dataset.cropMode === state.settings.cropMode);
    });
    $("ksMaxWidth").value = String(state.settings.maxWidth || 0);

    // Watermark panel sync
    document.querySelectorAll("[data-wm-mode]").forEach((b) => {
      b.classList.toggle("active", b.dataset.wmMode === state.settings.wmMode);
    });
    const wmOn = state.settings.wmMode !== "off";
    const wmIsLogo = state.settings.wmMode === "logo";
    $("ksWmControls").classList.toggle("hidden", !wmOn);
    $("ksWmTextWrap").classList.toggle("hidden", wmIsLogo);
    $("ksWmLogoWrap").classList.toggle("hidden", !wmIsLogo);
    $("ksWmText").value = state.settings.wmText;
    $("ksWmOpacity").value = state.settings.wmOpacity;
    $("ksWmOpacityVal").textContent = `${state.settings.wmOpacity}%`;
    $("ksWmScale").value = state.settings.wmScale;
    $("ksWmScaleVal").textContent = `${state.settings.wmScale}%`;

    // Rename panel sync
    $("ksRenameToggle").checked = Boolean(state.isPro && state.settings.renameEnabled);
    $("ksRenameInputs").classList.toggle("hidden", !(state.isPro && state.settings.renameEnabled));
    $("ksRenamePrefix").value = state.settings.renamePrefix;
    $("ksRenameStart").value = state.settings.renameStart;
    $("ksRenamePad").value = String(state.settings.renamePad);
    updateRenamePreview();
    updateProBadgesUI();
  }

  function updateRenamePreview() {
    const el = $("ksRenamePreview");
    if (!el) return;
    const prefix = (state.settings.renamePrefix || "Photo-").replace(/[\\/:*?"<>|]/g, "");
    const num = String(Math.max(0, Number(state.settings.renameStart || 1))).padStart(
      Number(state.settings.renamePad || 3),
      "0"
    );
    const ext = state.settings.format === "webp" ? "webp" : state.settings.format === "png" ? "png" : state.settings.format === "pdf" ? "pdf" : "jpg";
    el.textContent = `Preview: ${prefix}${num}.${ext}`;
  }

  // -----------------------------------------------------------------------
  // Pro Modal & Dual-Insurance License Activation
  // -----------------------------------------------------------------------
  function updateProBadgesUI() {
    const navBtn = $("ksNavProBtn");
    const dropLimit = $("ksDropLimitPill");
    if (state.isPro) {
      if (navBtn) {
        navBtn.className = "ks-pro-active-pill";
        navBtn.textContent = state.licenseMasked ? `Pro • ${state.licenseMasked}` : "Pro Active";
      }
      if (dropLimit) {
        dropLimit.textContent = "Pro Active · Unlimited Bulk, PDF & Watermarks";
        dropLimit.classList.add("is-pro");
      }
    } else {
      if (navBtn) {
        navBtn.className = "ks-btn ks-btn-dark ks-btn-sm";
        navBtn.textContent = `Unlock Pro $${CFG.priceUsd || "9.90"}`;
      }
      if (dropLimit) {
        const rem = getDailyRemaining();
        if (state.settings.format === "pdf") {
          dropLimit.textContent = `Free: ${state.freePdfLimit}/PDF · ${rem.pdfLeft} pages/day left`;
        } else {
          dropLimit.textContent = `Free: ${state.freeLimit}/batch · ${rem.imgLeft}/day left`;
        }
        dropLimit.classList.remove("is-pro");
      }
    }
  }

  function openProModal(reason = "nav", ctx = {}) {
    const modal = $("ksProModal");
    if (!modal) return;
    const contextEl = $("ksModalContext");
    const freeFallbackBtn = $("ksProcessFreeLimitBtn");
    const price = CFG.priceUsd || "9.90";

    freeFallbackBtn.classList.add("hidden");
    contextEl.classList.add("hidden");

    if (reason === "daily_limit") {
      const slice = Math.max(0, Number(ctx.remainingToday || 0));
      if (slice === 0) {
        contextEl.innerHTML = `You've reached today's free daily limit (<strong>${state.freeDailyLimit} images/day</strong>). Unlock KiloSnap Pro once for <strong>$${price}</strong> to remove all batch &amp; daily limits forever — zero subscriptions.`;
      } else {
        contextEl.innerHTML = `You dropped <strong>${ctx.droppedCount} images</strong>, and have <strong>${slice} free image${slice > 1 ? "s" : ""} left today</strong> (${state.freeDailyLimit}/day free limit). Unlock Pro once for <strong>$${price}</strong> for unlimited batch &amp; daily processing forever.`;
        freeFallbackBtn.textContent = `Process remaining ${slice} image${slice > 1 ? "s" : ""} free instead`;
        freeFallbackBtn.dataset.fallbackMode = "enqueue_slice";
        freeFallbackBtn.dataset.sliceCount = String(slice);
        freeFallbackBtn.classList.remove("hidden");
      }
      contextEl.classList.remove("hidden");
    } else if (reason === "pdf_daily_limit") {
      const slice = Math.max(0, Number(ctx.remainingToday || 0));
      if (slice === 0) {
        contextEl.innerHTML = `You've reached today's free PDF limit (<strong>${state.freePdfDailyLimit} PDF pages/day</strong>). Unlock KiloSnap Pro once for <strong>$${price}</strong> to merge unlimited PDF pages every day forever — no monthly fees.`;
      } else {
        contextEl.innerHTML = `You selected <strong>${ctx.droppedCount} pages</strong>, and have <strong>${slice} free PDF page${slice > 1 ? "s" : ""} left today</strong> (${state.freePdfDailyLimit} pages/day free limit). Unlock Pro once for <strong>$${price}</strong> for unlimited PDF merging forever.`;
        freeFallbackBtn.textContent = `Merge ${slice} page${slice > 1 ? "s" : ""} free instead`;
        freeFallbackBtn.dataset.fallbackMode = ctx.fromDownload ? "pdf_download_slice" : "enqueue_slice";
        freeFallbackBtn.dataset.sliceCount = String(slice);
        freeFallbackBtn.classList.remove("hidden");
      }
      contextEl.classList.remove("hidden");
    } else if (reason === "pdf_limit") {
      const remaining =
        ctx.maxFreeSlice !== undefined
          ? Math.max(0, Number(ctx.maxFreeSlice))
          : ctx.fromDownload
            ? state.freePdfLimit
            : Math.max(0, state.freePdfLimit - (ctx.existingCount || 0));
      contextEl.innerHTML = `You selected <strong>${ctx.droppedCount} pages</strong>. Free merges up to <strong>${state.freePdfLimit} PDF pages</strong> per merge (${state.freePdfDailyLimit}/day) — unlock unlimited 50+ page PDF merging &amp; all Pro tools forever for a one-time <strong>$${price}</strong>.`;
      contextEl.classList.remove("hidden");
      if (remaining > 0) {
        freeFallbackBtn.textContent = `Merge first ${remaining} pages free instead`;
        freeFallbackBtn.dataset.fallbackMode = ctx.fromDownload ? "pdf_download_slice" : "enqueue_slice";
        freeFallbackBtn.dataset.sliceCount = String(remaining);
        freeFallbackBtn.classList.remove("hidden");
      }
    } else if (reason === "batch_limit") {
      const remaining =
        ctx.maxFreeSlice !== undefined
          ? Math.max(0, Number(ctx.maxFreeSlice))
          : Math.max(0, state.freeLimit - (ctx.existingCount || 0));
      contextEl.innerHTML = `You dropped <strong>${ctx.droppedCount} images</strong>. Free processes up to <strong>${state.freeLimit} per batch</strong> (${state.freeDailyLimit}/day) — unlock unlimited batch &amp; daily processing forever for a single <strong>$${price}</strong>.`;
      contextEl.classList.remove("hidden");
      if (remaining > 0) {
        freeFallbackBtn.textContent = `Process first ${remaining} images free instead`;
        freeFallbackBtn.dataset.fallbackMode = "enqueue_slice";
        freeFallbackBtn.dataset.sliceCount = String(remaining);
        freeFallbackBtn.classList.remove("hidden");
      }
    } else if (reason === "watermark_pro") {
      contextEl.innerHTML = `<strong>Full-Screen Tiled Anti-Theft</strong> &amp; <strong>Custom Transparent PNG Logo</strong> watermarks are KiloSnap Pro features — unlock once for <strong>$${price}</strong> lifetime (corner text watermarks stay free).`;
      contextEl.classList.remove("hidden");
    } else if (reason === "rename_pro") {
      contextEl.innerHTML = `<strong>Batch Sequential Renaming</strong> (e.g. <code>Invoice-001.jpg</code>) is included in KiloSnap Pro — unlock once for <strong>$${price}</strong> lifetime with zero subscriptions.`;
      contextEl.classList.remove("hidden");
    }

    $("ksLicenseError").textContent = "";
    modal.classList.remove("hidden");
    setTimeout(() => {
      const inp = $("ksLicenseInput");
      if (inp) inp.focus();
    }, 60);
  }

  function closeProModal() {
    const modal = $("ksProModal");
    if (modal) modal.classList.add("hidden");
    state.pendingOverflowFiles = null;
    state.pendingProAction = null;
  }

  async function verifyProStatusSilently() {
    try {
      const storedToken = localStorage.getItem("ks_pro_token") || "";
      const headers = storedToken ? { "x-kilosnap-token": storedToken } : {};
      const res = await fetch(`/api/license/status?device_id=${encodeURIComponent(state.deviceId)}`, {
        credentials: "same-origin",
        headers,
      });
      if (!res.ok) return;
      const data = await res.json();
      state.isPro = Boolean(data.pro);
      state.licenseMasked = data.license_masked || "";
      if (!state.isPro && storedToken) {
        localStorage.removeItem("ks_pro_token");
      }
      syncSettingsUI();
    } catch {
      // keep SSR initial state
    }
  }

  async function activateLicenseKey(e) {
    e.preventDefault();
    const input = $("ksLicenseInput");
    const btn = $("ksActivateBtn");
    const errEl = $("ksLicenseError");
    const key = (input.value || "").trim().toUpperCase();
    if (!key) return;

    errEl.textContent = "";
    btn.disabled = true;
    btn.textContent = "Verifying...";

    try {
      const res = await fetch("/api/license/activate", {
        method: "POST",
        credentials: "same-origin",
        headers: { "Content-Type": "application/json" },
        body: JSON.stringify({ license_key: key, device_id: state.deviceId }),
      });
      const data = await res.json();
      if (!res.ok || !data.ok) {
        errEl.textContent = data.error || "Invalid license key.";
        return;
      }

      state.isPro = true;
      state.licenseMasked = data.license_masked || "";
      if (data.token) {
        try {
          localStorage.setItem("ks_pro_token", data.token);
        } catch {
          // ignore
        }
      }
      syncSettingsUI();
      showToast("KiloSnap Pro unlocked! All lifetime tools are active.");

      const pendingFiles = state.pendingOverflowFiles;
      const pendingAction = state.pendingProAction;
      closeProModal();
      if (typeof pendingAction === "function") pendingAction();
      if (pendingFiles && pendingFiles.length) enqueueFiles(pendingFiles);
    } catch {
      errEl.textContent = "Network error. Please try again.";
    } finally {
      btn.disabled = false;
      btn.textContent = "Activate Key";
    }
  }

  // -----------------------------------------------------------------------
  // Event Binding
  // -----------------------------------------------------------------------
  function bindEvents() {
    const dropzone = $("ksDropzone");
    const fileInput = $("ksFileInput");

    dropzone.addEventListener("click", () => fileInput.click());
    dropzone.addEventListener("keydown", (e) => {
      if (e.key === "Enter" || e.key === " ") {
        e.preventDefault();
        fileInput.click();
      }
    });
    fileInput.addEventListener("change", () => {
      if (fileInput.files && fileInput.files.length) {
        handleIncomingFiles(fileInput.files);
        fileInput.value = "";
      }
    });

    ["dragenter", "dragover"].forEach((evt) => {
      dropzone.addEventListener(evt, (e) => {
        e.preventDefault();
        e.stopPropagation();
        dropzone.classList.add("dragover");
      });
    });
    ["dragleave", "drop"].forEach((evt) => {
      dropzone.addEventListener(evt, (e) => {
        e.preventDefault();
        e.stopPropagation();
        dropzone.classList.remove("dragover");
      });
    });
    dropzone.addEventListener("drop", (e) => {
      if (e.dataTransfer && e.dataTransfer.files) {
        handleIncomingFiles(e.dataTransfer.files);
      }
    });

    // Global paste support
    document.addEventListener("paste", (e) => {
      if (document.activeElement && ["INPUT", "TEXTAREA"].includes(document.activeElement.tagName)) return;
      const items = e.clipboardData && e.clipboardData.items;
      if (!items) return;
      const files = [];
      for (const it of items) {
        if (it.kind === "file") {
          const f = it.getAsFile();
          if (f) files.push(f);
        }
      }
      if (files.length) handleIncomingFiles(files);
    });

    // Primary Control Bar
    document.querySelectorAll("[data-mode-btn]").forEach((btn) => {
      btn.addEventListener("click", () => {
        state.settings.mode = btn.dataset.modeBtn;
        syncSettingsUI();
      });
    });

    $("ksTargetKb").addEventListener("input", (e) => {
      const v = parseInt(e.target.value, 10);
      if (v >= 5 && v <= 10000) {
        state.settings.targetKB = v;
        document.querySelectorAll("[data-kb-chip]").forEach((c) => {
          c.classList.toggle("active", Number(c.dataset.kbChip) === v);
        });
      }
    });

    document.querySelectorAll("[data-kb-chip]").forEach((chip) => {
      chip.addEventListener("click", () => {
        state.settings.targetKB = Number(chip.dataset.kbChip);
        state.settings.mode = "exact_kb";
        syncSettingsUI();
      });
    });

    $("ksQualitySlider").addEventListener("input", (e) => {
      state.settings.quality = Number(e.target.value);
      $("ksQualityVal").textContent = `${state.settings.quality}%`;
    });

    document.querySelectorAll("[data-fmt-btn]").forEach((btn) => {
      btn.addEventListener("click", () => {
        const prev = state.settings.format;
        state.settings.format = btn.dataset.fmtBtn;
        syncSettingsUI();
        if (state.items.length && prev !== state.settings.format) {
          renderQueueContainer();
        }
      });
    });

    document.querySelectorAll("[data-bg-btn]").forEach((btn) => {
      btn.addEventListener("click", () => {
        state.settings.bgColor = btn.dataset.bgBtn;
        syncSettingsUI();
      });
    });

    // Collapsible More Tools Drawer
    $("ksMoreToolsBtn").addEventListener("click", () => {
      state.drawerOpen = !state.drawerOpen;
      syncSettingsUI();
    });

    document.querySelectorAll("[data-drawer-tab]").forEach((tab) => {
      tab.addEventListener("click", () => {
        state.activeDrawerTab = tab.dataset.drawerTab;
        syncSettingsUI();
      });
    });

    // Resize & Crop Controls
    document.querySelectorAll("[data-resize-preset]").forEach((btn) => {
      btn.addEventListener("click", () => {
        const key = btn.dataset.resizePreset;
        state.settings.resizePreset = key;
        const p = RESIZE_PRESETS[key];
        if (p && p.w > 0 && p.h > 0) {
          state.settings.exactW = p.w;
          state.settings.exactH = p.h;
        } else if (key === "custom") {
          if (!state.settings.exactW) state.settings.exactW = 800;
          if (!state.settings.exactH) state.settings.exactH = 800;
        }
        syncSettingsUI();
      });
    });

    $("ksExactW").addEventListener("input", (e) => {
      const v = parseInt(e.target.value, 10);
      if (v > 0 && v <= 10000) {
        state.settings.exactW = v;
        state.settings.resizePreset = "custom";
        syncSettingsUI();
      }
    });

    $("ksExactH").addEventListener("input", (e) => {
      const v = parseInt(e.target.value, 10);
      if (v > 0 && v <= 10000) {
        state.settings.exactH = v;
        state.settings.resizePreset = "custom";
        syncSettingsUI();
      }
    });

    document.querySelectorAll("[data-crop-mode]").forEach((btn) => {
      btn.addEventListener("click", () => {
        state.settings.cropMode = btn.dataset.cropMode;
        syncSettingsUI();
      });
    });

    $("ksMaxWidth").addEventListener("change", (e) => {
      state.settings.maxWidth = Number(e.target.value) || 0;
    });

    // Watermark Controls
    document.querySelectorAll("[data-wm-mode]").forEach((btn) => {
      btn.addEventListener("click", () => {
        const targetMode = btn.dataset.wmMode;
        if ((targetMode === "tiled" || targetMode === "logo") && !state.isPro) {
          state.pendingProAction = () => {
            state.settings.wmMode = targetMode;
            syncSettingsUI();
          };
          openProModal("watermark_pro");
          return;
        }
        state.settings.wmMode = targetMode;
        syncSettingsUI();
      });
    });

    $("ksWmText").addEventListener("input", (e) => {
      state.settings.wmText = e.target.value;
    });
    $("ksWmOpacity").addEventListener("input", (e) => {
      state.settings.wmOpacity = Number(e.target.value);
      $("ksWmOpacityVal").textContent = `${state.settings.wmOpacity}%`;
    });
    $("ksWmScale").addEventListener("input", (e) => {
      state.settings.wmScale = Number(e.target.value);
      $("ksWmScaleVal").textContent = `${state.settings.wmScale}%`;
    });
    $("ksWmLogoInput").addEventListener("change", async (e) => {
      const f = e.target.files && e.target.files[0];
      if (!f) return;
      try {
        const img = await blobToHtmlImage(f);
        state.settings.wmLogoImg = img;
        state.settings.wmLogoName = f.name;
        $("ksWmLogoLabel").textContent = `Loaded: ${f.name}`;
        showToast("Logo watermark ready! Click Apply Settings to stamp.");
      } catch {
        showToast("Could not read logo PNG file.");
      }
    });

    // Bulk Rename Controls (Pro)
    $("ksRenameToggle").addEventListener("change", (e) => {
      if (e.target.checked && !state.isPro) {
        e.target.checked = false;
        state.pendingProAction = () => {
          state.settings.renameEnabled = true;
          syncSettingsUI();
        };
        openProModal("rename_pro");
        return;
      }
      state.settings.renameEnabled = e.target.checked;
      syncSettingsUI();
    });
    $("ksRenamePrefix").addEventListener("input", (e) => {
      state.settings.renamePrefix = e.target.value;
      updateRenamePreview();
    });
    $("ksRenameStart").addEventListener("input", (e) => {
      state.settings.renameStart = Math.max(0, parseInt(e.target.value, 10) || 1);
      updateRenamePreview();
    });
    $("ksRenamePad").addEventListener("change", (e) => {
      state.settings.renamePad = Number(e.target.value) || 3;
      updateRenamePreview();
    });

    // Batch actions
    $("ksDownloadAllBtn").addEventListener("click", downloadBatchOutput);
    $("ksReprocessBtn").addEventListener("click", () => {
      reprocessAll();
      showToast("Re-processing batch with updated settings...");
    });
    $("ksClearAllBtn").addEventListener("click", clearAllItems);

    // Queue item delegation
    $("ksQueueList").addEventListener("click", (e) => {
      const btn = e.target.closest("[data-action]");
      if (!btn) return;
      const id = Number(btn.dataset.id);
      const act = btn.dataset.action;
      if (act === "download") downloadSingle(id);
      if (act === "remove") removeItem(id);
      if (act === "up") moveItem(id, -1);
      if (act === "down") moveItem(id, 1);
    });

    // Pro Modal events
    $("ksNavProBtn").addEventListener("click", () => {
      if (state.isPro) {
        showToast(`KiloSnap Pro is active (${state.licenseMasked || "Lifetime"})`);
      } else {
        openProModal("nav");
      }
    });
    $("ksModalCloseBtn").addEventListener("click", closeProModal);
    $("ksProModal").addEventListener("click", (e) => {
      if (e.target === $("ksProModal")) closeProModal();
    });
    document.addEventListener("keydown", (e) => {
      if (e.key === "Escape") closeProModal();
    });
    $("ksLicenseForm").addEventListener("submit", activateLicenseKey);
    $("ksProcessFreeLimitBtn").addEventListener("click", () => {
      const mode = $("ksProcessFreeLimitBtn").dataset.fallbackMode;
      const count = Number($("ksProcessFreeLimitBtn").dataset.sliceCount || 0);
      const pending = state.pendingOverflowFiles;
      closeProModal();
      if (mode === "pdf_download_slice") {
        const limitSlice = count > 0 ? count : state.freePdfLimit;
        const done = state.items.filter((i) => i.status === "done" && i.outBlob).slice(0, limitSlice);
        if (done.length) exportMergedPdf(done);
      } else if (pending && count > 0) {
        enqueueFiles(pending.slice(0, count));
      }
    });
  }

  // Init
  document.addEventListener("DOMContentLoaded", () => {
    syncSettingsUI();
    bindEvents();
    verifyProStatusSilently();
  });
})();

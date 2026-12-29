/* Library of Local Parametrices — Client-side interactivity (zero external deps, file:// safe) */
(function () {
  "use strict";

  const STORAGE_KEY = "color-scheme";
  const SAVED_EQS_KEY = "llp-saved-eqs-v1";
  // Masked email relay: replace YOUR_FORMSUBMIT_HASH with your 32-char FormSubmit token
  // (or a Formspree endpoint) to submit directly via AJAX without exposing any email address.
  const FORMSUBMIT_AJAX_ENDPOINT = "https://formsubmit.co/ajax/YOUR_FORMSUBMIT_HASH";
  const FORMSUBMIT_HOSTED_FALLBACK = "https://formsubmit.co/el/neyote";

  const mql = window.matchMedia("(prefers-color-scheme: dark)");

  function getMeta() {
    return document.querySelector('meta[name="color-scheme"]');
  }

  function currentRenderedScheme() {
    const meta = getMeta();
    const content = meta ? meta.content : "light dark";
    if (content === "dark" || content === "light") return content;
    return mql.matches ? "dark" : "light";
  }

  function applyStoredScheme(val) {
    const meta = getMeta();
    if (!meta) return;
    meta.content = (val === "light" || val === "dark") ? val : "light dark";
  }

  let lastToastMsg = "";
  function showToast(msg) {
    let el = document.getElementById("llp-toast");
    if (!el) {
      el = document.createElement("div");
      el.id = "llp-toast";
      el.className = "toast";
      el.setAttribute("role", "status");
      el.setAttribute("aria-live", "polite");
      document.body.appendChild(el);
    }
    let out = msg;
    if (out === lastToastMsg) out += "\u00A0";
    lastToastMsg = out;
    el.textContent = out;
    el.classList.add("show");
    clearTimeout(el._timer);
    el._timer = setTimeout(() => {
      el.classList.remove("show");
      el.textContent = "";
    }, 2000);
  }

  function legacyCopy(text) {
    const prev = document.activeElement;
    const ta = document.createElement("textarea");
    ta.value = text;
    ta.setAttribute("readonly", "");
    ta.style.cssText = "position:fixed;inset-block-start:0;opacity:0";
    document.body.appendChild(ta);
    ta.select();
    try {
      return document.execCommand("copy");
    } finally {
      ta.remove();
      if (prev && typeof prev.focus === "function") {
        prev.focus({ preventScroll: true });
      }
    }
  }

  async function copyText(text, label, triggerBtn) {
    let ok = false;
    try {
      if (navigator.clipboard && navigator.clipboard.writeText) {
        await navigator.clipboard.writeText(text);
        ok = true;
      } else {
        ok = legacyCopy(text);
      }
    } catch (_err) {
      ok = legacyCopy(text);
    }
    if (triggerBtn) {
      clearTimeout(triggerBtn._copyTimer);
      triggerBtn.removeAttribute("data-copied");
      triggerBtn.removeAttribute("data-failed");
      triggerBtn.setAttribute(ok ? "data-copied" : "data-failed", "");
      triggerBtn._copyTimer = setTimeout(() => {
        triggerBtn.removeAttribute("data-copied");
        triggerBtn.removeAttribute("data-failed");
      }, 1800);
    }
    showToast(ok ? (label || "Copied") : "Copy blocked by browser");
  }

  /* Light-dismiss fallback for <dialog closedby="any"> on browsers without closedBy (e.g. Safari) */
  function attachLightDismissFallback(dialog) {
    if ("closedBy" in HTMLDialogElement.prototype) return;
    const outside = (e) => {
      const r = dialog.getBoundingClientRect();
      return e.clientX < r.left || e.clientX > r.right || e.clientY < r.top || e.clientY > r.bottom;
    };
    let pressedOutside = false;
    dialog.addEventListener("pointerdown", (e) => { pressedOutside = outside(e); });
    dialog.addEventListener("pointerup", (e) => {
      if (pressedOutside && outside(e)) dialog.close();
      pressedOutside = false;
    });
  }

  /* 1. Theme toggle following two-state system-revert semantics */
  function initThemeToggle() {
    const btn = document.getElementById("theme-toggle");
    if (!btn) return;
    btn.addEventListener("click", () => {
      const rendered = currentRenderedScheme();
      const target = rendered === "dark" ? "light" : "dark";
      const system = mql.matches ? "dark" : "light";
      try {
        if (target === system) {
          localStorage.removeItem(STORAGE_KEY);
          applyStoredScheme(null);
        } else {
          localStorage.setItem(STORAGE_KEY, target);
          applyStoredScheme(target);
        }
      } catch (_err) {
        applyStoredScheme(target === system ? null : target);
      }
    });

    window.addEventListener("storage", (ev) => {
      if (ev.key === STORAGE_KEY) applyStoredScheme(ev.newValue);
    });
  }

  /* 2. Hover-activated Equation Menu (Copy LaTeX, Copy Ref, Save Equation) */
  function loadSavedEqs() {
    try {
      const raw = localStorage.getItem(SAVED_EQS_KEY);
      const arr = raw ? JSON.parse(raw) : [];
      return Array.isArray(arr) ? arr : [];
    } catch (_e) {
      return [];
    }
  }

  function storeSavedEqs(list) {
    try {
      localStorage.setItem(SAVED_EQS_KEY, JSON.stringify(list));
    } catch (_e) {}
  }

  function initEquationTools() {
    const pageTitle = (document.querySelector("h1.chapter-title")?.textContent || document.title || "").trim();
    const baseHref = window.location.href.split("#")[0];

    let savedFab = null;
    let savedDlg = null;

    function eqKey(id) {
      return baseHref + "#" + id;
    }

    function ensureSavedUi() {
      if (!savedFab) {
        savedFab = document.createElement("button");
        savedFab.type = "button";
        savedFab.id = "saved-eqs-fab";
        savedFab.className = "saved-eqs-fab";
        savedFab.hidden = true;
        savedFab.addEventListener("click", () => {
          renderSavedDialog();
          if (typeof savedDlg.showModal === "function") savedDlg.showModal();
          else savedDlg.setAttribute("open", "");
        });
        document.body.appendChild(savedFab);
      }
      if (!savedDlg) {
        savedDlg = document.createElement("dialog");
        savedDlg.id = "saved-eqs-dialog";
        savedDlg.className = "saved-eqs-dialog";
        savedDlg.setAttribute("closedby", "any");
        savedDlg.setAttribute("aria-labelledby", "saved-eqs-title");
        savedDlg.innerHTML =
          '<div class="dialog-header">' +
            '<h1 id="saved-eqs-title" style="margin:0;font-size:1.05rem;">Saved Equations</h1>' +
            '<button class="dialog-close" type="button" data-close-saved aria-label="Close">×</button>' +
          '</div>' +
          '<div class="saved-eqs-list" id="saved-eqs-list"></div>' +
          '<div class="dialog-actions" style="padding:0.75rem 1.25rem;margin-top:0;">' +
            '<button class="btn" type="button" id="saved-eqs-clear">Clear all</button>' +
            '<button class="btn btn-primary" type="button" id="saved-eqs-copy-all">Copy all LaTeX</button>' +
          '</div>';
        document.body.appendChild(savedDlg);
        attachLightDismissFallback(savedDlg);

        savedDlg.querySelector("[data-close-saved]").addEventListener("click", () => savedDlg.close());
        savedDlg.querySelector("#saved-eqs-clear").addEventListener("click", () => {
          storeSavedEqs([]);
          syncSavedUi();
          renderSavedDialog();
          showToast("Cleared saved equations");
        });
        savedDlg.querySelector("#saved-eqs-copy-all").addEventListener("click", () => {
          const list = loadSavedEqs();
          if (!list.length) return;
          const combined = list.map((item) => "% " + item.chapter + " " + item.tag + "\n" + item.tex).join("\n\n");
          copyText(combined, "Copied all saved LaTeX");
        });
      }
    }

    function renderSavedDialog() {
      if (!savedDlg) return;
      const container = savedDlg.querySelector("#saved-eqs-list");
      const list = loadSavedEqs();
      container.innerHTML = "";
      if (!list.length) {
        const empty = document.createElement("p");
        empty.style.cssText = "margin:0.5rem 0;color:var(--muted);font-size:0.88rem;";
        empty.textContent = "No equations saved yet. Hover over any equation and click Save.";
        container.appendChild(empty);
        return;
      }
      list.forEach((item) => {
        const card = document.createElement("div");
        card.className = "saved-eq-item";

        const head = document.createElement("div");
        head.className = "saved-eq-item-head";

        const label = document.createElement("strong");
        label.textContent = item.chapter + (item.tag ? " " + item.tag : "");

        const actions = document.createElement("span");
        actions.style.cssText = "display:inline-flex;gap:0.3rem;";

        const copyBtn = document.createElement("button");
        copyBtn.type = "button";
        copyBtn.className = "eq-btn";
        copyBtn.textContent = "Copy LaTeX";
        copyBtn.addEventListener("click", () => copyText(item.tex, "Copied LaTeX", copyBtn));

        const goLink = document.createElement("a");
        goLink.className = "eq-btn";
        goLink.href = item.url;
        goLink.textContent = "Open";
        goLink.addEventListener("click", () => savedDlg.close());

        const delBtn = document.createElement("button");
        delBtn.type = "button";
        delBtn.className = "eq-btn";
        delBtn.textContent = "Remove";
        delBtn.addEventListener("click", () => {
          const next = loadSavedEqs().filter((x) => x.key !== item.key);
          storeSavedEqs(next);
          syncSavedUi();
          renderSavedDialog();
        });

        actions.append(copyBtn, goLink, delBtn);
        head.append(label, actions);

        const pre = document.createElement("pre");
        pre.textContent = item.tex;

        card.append(head, pre);
        container.appendChild(card);
      });
    }

    function syncSavedUi() {
      const list = loadSavedEqs();
      const savedSet = new Set(list.map((x) => x.key));
      if (savedFab) {
        savedFab.hidden = list.length === 0;
        savedFab.textContent = "★ Saved (" + list.length + ")";
      }
      document.querySelectorAll(".eq-block[id]").forEach((block) => {
        const saveBtn = block.querySelector("[data-save-eq]");
        if (!saveBtn) return;
        const isSaved = savedSet.has(eqKey(block.id));
        saveBtn.setAttribute("data-saved", isSaved ? "true" : "false");
        saveBtn.setAttribute("aria-pressed", isSaved ? "true" : "false");
        saveBtn.textContent = isSaved ? "Saved ★" : "Save";
      });
    }

    ensureSavedUi();

    document.querySelectorAll(".eq-block").forEach((block) => {
      const tex = (block.getAttribute("data-tex") || "").trim();
      const tag = (block.querySelector(".eq-tag")?.textContent || "").trim();
      const id = block.id || "";
      let tools = block.querySelector(".eq-tools");
      if (!tools) {
        let meta = block.querySelector(".eq-meta");
        if (!meta) {
          meta = document.createElement("div");
          meta.className = "eq-meta";
          block.appendChild(meta);
        }
        tools = document.createElement("span");
        tools.className = "eq-tools";
        meta.appendChild(tools);
      }

      tools.setAttribute("role", "group");
      tools.setAttribute("aria-label", tag ? "Actions for equation " + tag : "Equation actions");
      tools.innerHTML = "";

      const copyTexBtn = document.createElement("button");
      copyTexBtn.type = "button";
      copyTexBtn.className = "eq-btn";
      copyTexBtn.setAttribute("data-copy-tex", "");
      copyTexBtn.textContent = "Copy LaTeX";
      copyTexBtn.addEventListener("click", () => copyText(tex, "Copied LaTeX", copyTexBtn));
      tools.appendChild(copyTexBtn);

      if (id) {
        const copyRefBtn = document.createElement("button");
        copyRefBtn.type = "button";
        copyRefBtn.className = "eq-btn";
        copyRefBtn.setAttribute("data-copy-link", "");
        copyRefBtn.textContent = "Copy Ref";
        copyRefBtn.addEventListener("click", () => {
          const url = baseHref + "#" + id;
          try { history.replaceState(null, "", "#" + id); } catch (_e) {}
          const citeText = tag
            ? "\\cite[" + pageTitle + ", " + tag + "]{Mazzuca:LLP} (" + url + ")"
            : url;
          copyText(citeText, "Copied equation reference", copyRefBtn);
        });
        tools.appendChild(copyRefBtn);

        const saveBtn = document.createElement("button");
        saveBtn.type = "button";
        saveBtn.className = "eq-btn";
        saveBtn.setAttribute("data-save-eq", "");
        saveBtn.setAttribute("aria-pressed", "false");
        saveBtn.textContent = "Save";
        saveBtn.addEventListener("click", () => {
          const key = eqKey(id);
          const list = loadSavedEqs();
          const exists = list.some((x) => x.key === key);
          const next = exists
            ? list.filter((x) => x.key !== key)
            : list.concat([{ key, chapter: pageTitle, tag, tex, url: key }]);
          storeSavedEqs(next);
          syncSavedUi();
          showToast(exists ? "Removed from saved" : "Saved equation");
        });
        tools.appendChild(saveBtn);
      }
    });

    syncSavedUi();

    document.querySelectorAll("[data-copy-target]").forEach((btn) => {
      btn.addEventListener("click", () => {
        const target = document.getElementById(btn.getAttribute("data-copy-target"));
        if (target) copyText(target.textContent, "Copied BibTeX", btn);
      });
    });
  }

  /* 3. Synchronized hover/click between SVG contour rays and jump-matrix table rows */
  function initContourSync() {
    document.querySelectorAll(".rhp-visual-grid").forEach((grid) => {
      const rays = Array.from(grid.querySelectorAll(".svg-ray[data-ray]"));
      const rows = Array.from(grid.querySelectorAll("tr[data-ray]"));
      if (!rays.length && !rows.length) return;

      let pinned = null;

      function highlight(rayId) {
        rays.forEach((g) => g.classList.toggle("is-active", g.getAttribute("data-ray") === rayId));
        rows.forEach((tr) => tr.classList.toggle("is-active", tr.getAttribute("data-ray") === rayId));
      }

      rays.forEach((g) => {
        const id = g.getAttribute("data-ray");
        g.addEventListener("mouseenter", () => highlight(id));
        g.addEventListener("mouseleave", () => highlight(pinned));
        g.addEventListener("click", () => {
          pinned = pinned === id ? null : id;
          highlight(pinned);
          const row = rows.find((r) => r.getAttribute("data-ray") === id);
          if (row && pinned) row.scrollIntoView({ behavior: "smooth", block: "nearest" });
        });
      });

      rows.forEach((tr) => {
        const id = tr.getAttribute("data-ray");
        tr.addEventListener("mouseenter", () => highlight(id));
        tr.addEventListener("mouseleave", () => highlight(pinned));
        tr.addEventListener("click", () => {
          pinned = pinned === id ? null : id;
          highlight(pinned);
        });
      });
    });
  }

  /* 3b. Fullscreen modal for Ray Plot + Jump Matrix Table (preserves exact 3:2 proportion) */
  function initVisualFullscreen() {
    const grids = Array.from(document.querySelectorAll(".rhp-visual-grid"));
    if (!grids.length) return;

    const dlg = document.createElement("dialog");
    dlg.id = "visual-fs-dialog";
    dlg.className = "visual-fs-dialog";
    dlg.setAttribute("closedby", "any");
    dlg.setAttribute("aria-labelledby", "visual-fs-title");
    dlg.innerHTML =
      '<div class="dialog-header">' +
        '<h1 id="visual-fs-title" style="margin:0;font-size:1.05rem;">Contour &amp; Jump Matrices</h1>' +
        '<button class="dialog-close" type="button" data-close-fs aria-label="Close fullscreen">×</button>' +
      '</div>' +
      '<div class="visual-fs-body"></div>';
    document.body.appendChild(dlg);
    attachLightDismissFallback(dlg);

    const bodyEl = dlg.querySelector(".visual-fs-body");
    const titleEl = dlg.querySelector("#visual-fs-title");
    let activeGrid = null;
    let placeholder = null;

    function restoreGrid() {
      if (activeGrid && placeholder && placeholder.parentNode) {
        activeGrid.classList.remove("is-fullscreen");
        placeholder.parentNode.replaceChild(activeGrid, placeholder);
      }
      activeGrid = null;
      placeholder = null;
    }

    dlg.querySelector("[data-close-fs]").addEventListener("click", () => dlg.close());
    dlg.addEventListener("close", restoreGrid);

    grids.forEach((grid) => {
      const cardTitle = grid.querySelector(".diagram-card .card-title");
      if (!cardTitle) return;

      const btn = document.createElement("button");
      btn.type = "button";
      btn.className = "visual-fs-btn";
      btn.setAttribute("aria-label", "Open contour diagram and jump matrix table in fullscreen");
      btn.textContent = "⛶ Fullscreen";

      const badge = cardTitle.querySelector(".badge");
      if (badge) {
        const rightWrap = document.createElement("span");
        rightWrap.className = "card-title-right";
        badge.parentNode.insertBefore(rightWrap, badge);
        rightWrap.append(badge, btn);
      } else {
        cardTitle.appendChild(btn);
      }

      btn.addEventListener("click", () => {
        if (activeGrid) restoreGrid();
        const heading = document.querySelector("h1.chapter-title")?.textContent?.trim();
        titleEl.textContent = heading ? heading + " — Contour & Jump Matrices" : "Contour & Jump Matrices";
        placeholder = document.createComment("visual-fs-placeholder");
        grid.parentNode.insertBefore(placeholder, grid);
        grid.classList.add("is-fullscreen");
        bodyEl.appendChild(grid);
        activeGrid = grid;
        if (typeof dlg.showModal === "function") dlg.showModal();
        else dlg.setAttribute("open", "");
      });
    });
  }

  /* 4. Landing page search, filter pills, ray-count & origin-singularity selectors */
  function initIndexSearch() {
    const input = document.getElementById("catalog-search");
    const raySelect = document.getElementById("filter-rays");
    const originSelect = document.getElementById("filter-origin");
    const resetBtn = document.getElementById("filter-reset");
    const cards = Array.from(document.querySelectorAll(".chapter-card[data-tags]"));
    const rows = Array.from(document.querySelectorAll("tr.decision-row[data-tags]"));
    const pills = Array.from(document.querySelectorAll(".pill-btn[data-filter]"));
    if (!input && !pills.length && !raySelect && !originSelect) return;

    let activeFilter = "all";

    function apply() {
      const q = (input ? input.value : "").trim().toLowerCase();
      const rayVal = raySelect ? raySelect.value : "all";
      const originVal = originSelect ? originSelect.value : "all";

      function match(el) {
        const wave = el.getAttribute("data-wave") || "";
        const rank = el.getAttribute("data-rank") || "";
        const kind = el.getAttribute("data-kind") || "";
        const rays = (el.getAttribute("data-rays") || "").split(/\s+/).filter(Boolean);
        const origin = el.getAttribute("data-origin") || "";
        const hay = (el.getAttribute("data-tags") + " " + el.textContent).toLowerCase();

        const fOk =
          activeFilter === "all" ||
          (activeFilter === "regular" && kind === "regular") ||
          (activeFilter === "transition" && kind === "transition") ||
          (activeFilter === "rank2" && rank === "2") ||
          (activeFilter === "rank3plus" && (rank === "3" || rank === "4")) ||
          (activeFilter === "open" && wave === "open");

        const rOk = rayVal === "all" || rays.includes(rayVal);
        const oOk = originVal === "all" || origin === originVal;
        const qOk = !q || hay.includes(q);
        return fOk && rOk && oOk && qOk;
      }

      cards.forEach((c) => { c.style.display = match(c) ? "" : "none"; });
      rows.forEach((r) => { r.style.display = match(r) ? "" : "none"; });
      const countEl = document.getElementById("catalog-count");
      if (countEl) {
        const chCards = cards.filter((c) => c.getAttribute("data-wave") !== "open");
        const shownCh = chCards.filter((c) => c.style.display !== "none").length;
        const openCards = cards.filter((c) => c.getAttribute("data-wave") === "open");
        const shownOpen = openCards.filter((c) => c.style.display !== "none").length;
        countEl.textContent = openCards.length
          ? shownCh + " of " + chCards.length + " chapters · " + shownOpen + " open higher-rank"
          : shownCh + " of " + chCards.length + " parametrices";
      }
      if (resetBtn) {
        const isFiltered = activeFilter !== "all" || rayVal !== "all" || originVal !== "all" || q.length > 0;
        resetBtn.style.display = isFiltered ? "" : "none";
      }
    }

    if (input) input.addEventListener("input", apply);
    if (raySelect) raySelect.addEventListener("change", apply);
    if (originSelect) originSelect.addEventListener("change", apply);
    pills.forEach((p) => {
      p.addEventListener("click", () => {
        activeFilter = p.getAttribute("data-filter");
        pills.forEach((x) => x.classList.toggle("active", x === p));
        apply();
      });
    });
    if (resetBtn) {
      resetBtn.addEventListener("click", () => {
        activeFilter = "all";
        pills.forEach((x) => x.classList.toggle("active", x.getAttribute("data-filter") === "all"));
        if (input) input.value = "";
        if (raySelect) raySelect.value = "all";
        if (originSelect) originSelect.value = "all";
        apply();
      });
    }
    apply();
  }

  /* 5. Active section highlight in sticky left ToC (CSS scroll-target-group + IO fallback) */
  function initTocScrollSpy() {
    const nav = document.querySelector("nav.toc-sidebar");
    if (!nav) return;
    const links = Array.from(nav.querySelectorAll('a[href^="#"]'));
    if (!links.length) return;

    if (typeof CSS !== "undefined" && CSS.supports && CSS.supports("scroll-target-group: auto")) {
      const syncAria = () => {
        const current = nav.querySelector("a:target-current");
        links.forEach((a) => a.setAttribute("aria-current", a === current ? "true" : "false"));
      };
      syncAria();
      document.addEventListener("scrollend", syncAria);
      return;
    }

    if (!("IntersectionObserver" in window)) return;
    const map = new Map();
    links.forEach((a) => {
      const id = a.getAttribute("href").slice(1);
      const sec = document.getElementById(id);
      if (sec) map.set(sec, a);
    });
    const io = new IntersectionObserver(
      (entries) => {
        entries.forEach((en) => {
          if (en.isIntersecting) {
            links.forEach((a) => {
              a.classList.remove("target-current", "active");
              a.setAttribute("aria-current", "false");
            });
            const active = map.get(en.target);
            if (active) {
              active.classList.add("target-current", "active");
              active.setAttribute("aria-current", "true");
            }
          }
        });
      },
      { rootMargin: "-15% 0px -70% 0px" }
    );
    map.forEach((_a, sec) => io.observe(sec));
  }

  /* 6. KaTeX auto-render helper */
  function initKaTeX() {
    if (typeof window.renderMathInElement !== "function") return;
    window.renderMathInElement(document.body, {
      delimiters: [
        { left: "$$", right: "$$", display: true },
        { left: "\\[", right: "\\]", display: true },
        { left: "$", right: "$", display: false },
        { left: "\\(", right: "\\)", display: false }
      ],
      throwOnError: false,
      macros: {
        "\\C": "\\mathbb{C}",
        "\\R": "\\mathbb{R}",
        "\\Z": "\\mathbb{Z}",
        "\\N": "\\mathbb{N}",
        "\\ii": "\\mathrm{i}",
        "\\ee": "\\mathrm{e}",
        "\\dd": "\\,\\mathrm{d}",
        "\\Ai": "\\operatorname{Ai}",
        "\\Bi": "\\operatorname{Bi}",
        "\\diag": "\\operatorname{diag}",
        "\\Tr": "\\operatorname{Tr}",
        "\\Res": "\\operatorname{Res}",
        "\\sgn": "\\operatorname{sgn}",
        "\\re": "\\operatorname{Re}",
        "\\im": "\\operatorname{Im}",
        "\\pLog": "\\operatorname{Log}",
        "\\pArg": "\\operatorname{Arg}",
        "\\id": "\\operatorname{id}",
        "\\sigmaone": "\\sigma_1",
        "\\sigmatwo": "\\sigma_2",
        "\\sigmathree": "\\sigma_3"
      }
    });
  }

  /* 7. Open <details> if URL hash targets inside it */
  function initHashDisclosure() {
    function openForHash() {
      if (!window.location.hash) return;
      const el = document.getElementById(window.location.hash.slice(1));
      if (!el) return;
      let parent = el.parentElement;
      while (parent) {
        if (parent.tagName === "DETAILS") parent.open = true;
        parent = parent.parentElement;
      }
    }
    window.addEventListener("hashchange", openForHash);
    openForHash();
  }

  /* 8. Make entire catalog cards clickable to open their HTML page */
  function initClickableCards() {
    document.querySelectorAll(".chapter-card").forEach((card) => {
      const targetLink = card.querySelector("h3 a[href]") || card.querySelector(".card-links a[href]");
      if (!targetLink) return;
      card.addEventListener("click", (ev) => {
        if (ev.target.closest("a, button")) return;
        const sel = window.getSelection && window.getSelection();
        if (sel && sel.toString().trim().length > 0) return;
        window.location.href = targetLink.getAttribute("href");
      });
    });
  }

  /* 9. Local <dialog> modals for Submit Parametrix and Contact Us (masked email relay) */
  function wireMaskedForm(dlg, form, statusEl, buildPayload, formatSummary) {
    const submitBtn = form.querySelector('button[type="submit"]');
    form.addEventListener("submit", async (ev) => {
      ev.preventDefault();
      if (!form.checkValidity()) {
        form.reportValidity();
        const firstInvalid = form.querySelector(":invalid");
        if (firstInvalid) firstInvalid.focus();
        return;
      }
      if (form.elements._honey && form.elements._honey.value) {
        dlg.close();
        return;
      }
      const payload = buildPayload(form);
      if (FORMSUBMIT_AJAX_ENDPOINT.includes("YOUR_FORMSUBMIT_HASH")) {
        const summary = formatSummary(payload);
        statusEl.innerHTML =
          'Your message is ready. Direct inline relay is awaiting activation—you can ' +
          '<a href="' + FORMSUBMIT_HOSTED_FALLBACK + '" target="_blank" rel="noopener"><strong>open the masked submission relay</strong></a> ' +
          'or <button type="button" class="eq-btn" data-copy-draft>copy your formatted message</button>.';
        const copyDraftBtn = statusEl.querySelector("[data-copy-draft]");
        if (copyDraftBtn) {
          copyDraftBtn.addEventListener("click", () => copyText(summary, "Copied message", copyDraftBtn));
        }
        return;
      }
      if (submitBtn) submitBtn.disabled = true;
      statusEl.textContent = "Sending…";
      try {
        const resp = await fetch(FORMSUBMIT_AJAX_ENDPOINT, {
          method: "POST",
          headers: { "Content-Type": "application/json", "Accept": "application/json" },
          body: JSON.stringify(payload)
        });
        if (!resp.ok) throw new Error("HTTP " + resp.status);
        statusEl.textContent = "Thank you! Your message has been sent.";
        form.reset();
        showToast("Message sent");
      } catch (_err) {
        statusEl.innerHTML =
          'Could not reach the relay (offline or blocked). You can also use the ' +
          '<a href="' + FORMSUBMIT_HOSTED_FALLBACK + '" target="_blank" rel="noopener">masked submission page</a>.';
      } finally {
        if (submitBtn) submitBtn.disabled = false;
      }
    });
  }

  function initModals() {
    const submitTriggers = document.querySelectorAll("[data-open-submit]");
    const contactTriggers = document.querySelectorAll("[data-open-contact]");
    if (!submitTriggers.length && !contactTriggers.length) return;

    if (submitTriggers.length && !document.getElementById("submit-parametrix-dialog")) {
      const dlg = document.createElement("dialog");
      dlg.id = "submit-parametrix-dialog";
      dlg.className = "submit-dialog";
      dlg.setAttribute("closedby", "any");
      dlg.setAttribute("aria-labelledby", "submit-dialog-title");
      dlg.innerHTML =
        '<div class="dialog-header">' +
          '<h1 id="submit-dialog-title" style="margin:0;font-size:1.08rem;">Submit a New Local Parametrix</h1>' +
          '<button class="dialog-close" type="button" data-close-dialog aria-label="Close">×</button>' +
        '</div>' +
        '<div class="dialog-body">' +
          '<p class="dialog-lead">Know an explicitly solved or canonical local Riemann–Hilbert problem missing from the library? Point us to the paper below and your suggestion will be forwarded privately to the maintainers.</p>' +
          '<form method="post" novalidate>' +
            '<input type="text" name="_honey" class="visually-hidden" tabindex="-1" aria-hidden="true" autocomplete="off">' +
            '<div class="form-field">' +
              '<label for="sub-name">Local Parametrix / Model Name <span aria-hidden="true">*</span></label>' +
              '<input id="sub-name" name="parametrix_name" type="text" required autofocus placeholder="e.g. Higher-Order Airy, Discrete Bessel">' +
            '</div>' +
            '<div class="form-field">' +
              '<label for="sub-paper">Paper Title, arXiv ID, or DOI <span aria-hidden="true">*</span></label>' +
              '<input id="sub-paper" name="paper_ref" type="text" required autocorrect="off" spellcheck="false" placeholder="e.g. Author (Year), Journal, arXiv:...">' +
            '</div>' +
            '<div class="form-field">' +
              '<label for="sub-notes">Local Regime, Rank, or Short Notes</label>' +
              '<textarea id="sub-notes" name="notes" placeholder="Briefly describe where it arises (rank, local singularity, section/theorem pointer)."></textarea>' +
            '</div>' +
            '<div class="form-field">' +
              '<label for="sub-email">Your Email (optional, for credit/follow-up)</label>' +
              '<input id="sub-email" name="submitter_email" type="email" autocomplete="email" autocorrect="off" autocapitalize="none" spellcheck="false" placeholder="name@university.edu">' +
            '</div>' +
            '<div class="dialog-actions">' +
              '<span></span>' +
              '<button class="btn btn-primary" type="submit">Submit Suggestion</button>' +
            '</div>' +
            '<div id="submit-status" class="dialog-status" role="status" aria-live="polite"></div>' +
          '</form>' +
        '</div>';
      document.body.appendChild(dlg);
      attachLightDismissFallback(dlg);

      const form = dlg.querySelector("form");
      const statusEl = dlg.querySelector("#submit-status");
      dlg.querySelector("[data-close-dialog]").addEventListener("click", () => dlg.close());
      wireMaskedForm(
        dlg,
        form,
        statusEl,
        (f) => ({
          _subject: "[Library of Local Parametrices] New parametrix: " + (f.elements.parametrix_name?.value || ""),
          parametrix_name: f.elements.parametrix_name?.value || "",
          paper_ref: f.elements.paper_ref?.value || "",
          notes: f.elements.notes?.value || "",
          email: f.elements.submitter_email?.value || ""
        }),
        (p) =>
          "Subject: " + p._subject + "\n" +
          "Parametrix: " + p.parametrix_name + "\n" +
          "Reference: " + p.paper_ref + "\n" +
          "Notes: " + p.notes + "\n" +
          "Reply email: " + p.email
      );

      submitTriggers.forEach((btn) => {
        btn.addEventListener("click", (ev) => {
          ev.preventDefault();
          statusEl.textContent = "";
          if (typeof dlg.showModal === "function") dlg.showModal();
          else dlg.setAttribute("open", "");
        });
      });
    }

    if (contactTriggers.length && !document.getElementById("contact-dialog")) {
      const dlg = document.createElement("dialog");
      dlg.id = "contact-dialog";
      dlg.className = "submit-dialog";
      dlg.setAttribute("closedby", "any");
      dlg.setAttribute("aria-labelledby", "contact-dialog-title");
      dlg.innerHTML =
        '<div class="dialog-header">' +
          '<h1 id="contact-dialog-title" style="margin:0;font-size:1.08rem;">Contact Us</h1>' +
          '<button class="dialog-close" type="button" data-close-dialog aria-label="Close">×</button>' +
        '</div>' +
        '<div class="dialog-body">' +
          '<p class="dialog-lead">Found a typo, sign error, Lean question, or want to collaborate on the Library of Local Parametrices? Send a note below—your message is forwarded privately to the maintainers.</p>' +
          '<form method="post" novalidate>' +
            '<input type="text" name="_honey" class="visually-hidden" tabindex="-1" aria-hidden="true" autocomplete="off">' +
            '<div class="form-field">' +
              '<label for="contact-name">Your Name <span aria-hidden="true">*</span></label>' +
              '<input id="contact-name" name="sender_name" type="text" required autofocus autocomplete="name" placeholder="Your name">' +
            '</div>' +
            '<div class="form-field">' +
              '<label for="contact-email">Your Email <span aria-hidden="true">*</span></label>' +
              '<input id="contact-email" name="sender_email" type="email" required autocomplete="email" autocorrect="off" autocapitalize="none" spellcheck="false" placeholder="name@university.edu">' +
            '</div>' +
            '<div class="form-field">' +
              '<label for="contact-topic">Subject <span aria-hidden="true">*</span></label>' +
              '<input id="contact-topic" name="topic" type="text" required placeholder="e.g. Sign check in Ch. 5, Lean question, general inquiry">' +
            '</div>' +
            '<div class="form-field">' +
              '<label for="contact-message">Message <span aria-hidden="true">*</span></label>' +
              '<textarea id="contact-message" name="message" required placeholder="Write your message here..."></textarea>' +
            '</div>' +
            '<div class="dialog-actions">' +
              '<span></span>' +
              '<button class="btn btn-primary" type="submit">Send Message</button>' +
            '</div>' +
            '<div id="contact-status" class="dialog-status" role="status" aria-live="polite"></div>' +
          '</form>' +
        '</div>';
      document.body.appendChild(dlg);
      attachLightDismissFallback(dlg);

      const form = dlg.querySelector("form");
      const statusEl = dlg.querySelector("#contact-status");
      dlg.querySelector("[data-close-dialog]").addEventListener("click", () => dlg.close());
      wireMaskedForm(
        dlg,
        form,
        statusEl,
        (f) => ({
          _subject: "[Library of Local Parametrices] Contact: " + (f.elements.topic?.value || ""),
          name: f.elements.sender_name?.value || "",
          email: f.elements.sender_email?.value || "",
          topic: f.elements.topic?.value || "",
          message: f.elements.message?.value || ""
        }),
        (p) =>
          "Subject: " + p._subject + "\n" +
          "From: " + p.name + " <" + p.email + ">\n" +
          "Topic: " + p.topic + "\n\n" + p.message
      );

      contactTriggers.forEach((btn) => {
        btn.addEventListener("click", (ev) => {
          ev.preventDefault();
          statusEl.textContent = "";
          if (typeof dlg.showModal === "function") dlg.showModal();
          else dlg.setAttribute("open", "");
        });
      });
    }
  }

  document.addEventListener("DOMContentLoaded", () => {
    initKaTeX();
    initThemeToggle();
    initEquationTools();
    initContourSync();
    initVisualFullscreen();
    initIndexSearch();
    initTocScrollSpy();
    initHashDisclosure();
    initClickableCards();
    initModals();
  });
})();

# Pinned Ubuntu 24.04 LTS base image
FROM ubuntu:24.04@sha256:168a88cc61bdd95c8f871e3903d4e0a525e340c2b28a70dadd6d1503ecc7c391 AS verifier

ENV DEBIAN_FRONTEND=noninteractive
ENV ELAN_HOME=/opt/elan
ENV PATH="/opt/venv/bin:/opt/elan/bin:/usr/local/bin:${PATH}"

RUN apt-get update && apt-get install -y --no-install-recommends \
    build-essential \
    ca-certificates \
    cmake \
    curl \
    g++ \
    gcc \
    git \
    jq \
    libgmp-dev \
    libmpfr-dev \
    make \
    nauty \
    pkg-config \
    python3 \
    python3-dev \
    xz-utils \
    z3 \
    zstd \
    && rm -rf /var/lib/apt/lists/*

# Build CaDiCaL SAT solver (pinned rel-3.1.0, supports DRAT and LRAT proof emission)
RUN git clone --depth 1 --branch rel-3.1.0 https://github.com/arminbiere/cadical.git /tmp/cadical \
    && cd /tmp/cadical \
    && ./configure \
    && make -j"$(nproc)" \
    && install -m 0755 build/cadical /usr/local/bin/cadical \
    && rm -rf /tmp/cadical

# Build drat-trim and lrat-check (pinned commit 2e3b2dc0ecf938addbd779d42877b6ed69d9a985)
RUN git clone https://github.com/marijnheule/drat-trim.git /tmp/drat-trim \
    && cd /tmp/drat-trim \
    && git checkout 2e3b2dc0ecf938addbd779d42877b6ed69d9a985 \
    && make -j"$(nproc)" drat-trim lrat-check \
    && install -m 0755 drat-trim /usr/local/bin/drat-trim \
    && install -m 0755 lrat-check /usr/local/bin/lrat-check \
    && rm -rf /tmp/drat-trim

# Install elan and pinned Lean 4 v4.33.1 (matches google-deepmind/formal-conjectures)
RUN curl -sSf https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh \
    | sh -s -- -y --default-toolchain leanprover/lean4:v4.33.1 --no-modify-path \
    && lean --version

# Pre-warm Mathlib v4.33.1 olean cache inside /opt/erdos-lean for offline (--network=none) verification
WORKDIR /opt/erdos-lean
COPY lean-base/lean-toolchain lean-base/lakefile.toml lean-base/ErdosBase.lean /opt/erdos-lean/
RUN lake update \
    && lake exe cache get \
    && lake build ErdosBase \
    && chmod -R a+rX /opt/erdos-lean /opt/elan

# Build lean4export (pinned v4.33 commit 15f6055e299ad5b89345e533cc2192f4cc00f659) against pinned Lean v4.33.1
RUN git clone https://github.com/leanprover/lean4export.git /tmp/lean4export \
    && cd /tmp/lean4export \
    && git checkout 15f6055e299ad5b89345e533cc2192f4cc00f659 \
    && printf 'leanprover/lean4:v4.33.1\n' > lean-toolchain \
    && lake build lean4export \
    && install -m 0755 .lake/build/bin/lean4export /usr/local/bin/lean4export \
    && rm -rf /tmp/lean4export

# Build independent Rust Lean 4 kernel nanoda_bin (pinned commit 3a2407216ee84a75f9e1aead6803d0578be06ae7, rustc 1.101.0)
RUN curl --proto '=https' --tlsv1.2 -sSf https://sh.rustup.rs | sh -s -- -y --profile minimal --default-toolchain 1.101.0 \
    && . "$HOME/.cargo/env" \
    && git clone https://github.com/ammkrn/nanoda_lib.git /tmp/nanoda \
    && cd /tmp/nanoda \
    && git checkout 3a2407216ee84a75f9e1aead6803d0578be06ae7 \
    && cargo build --release --locked -j"$(nproc)" \
    && install -m 0755 target/release/nanoda_bin /usr/local/bin/nanoda_bin \
    && rm -rf /tmp/nanoda "$HOME/.cargo" "$HOME/.rustup"

# Record the second kernel's tool pins in a file of their own, beside erdos-tool-versions.json
RUN printf '{"lean4export_commit":"15f6055e299ad5b89345e533cc2192f4cc00f659","nanoda_commit":"3a2407216ee84a75f9e1aead6803d0578be06ae7","lean_toolchain":"leanprover/lean4:v4.33.1"}\n' > /opt/erdos-second-kernel-versions.json

# Install pinned Vampire v5.1.2 first-order ATP + finite model builder (SHA-256 verified)
RUN curl -sSfL -o /tmp/vampire-Linux-X64.zip \
        https://github.com/vprover/vampire/releases/download/v5.1.2/vampire-Linux-X64.zip \
    && echo "133311fd46ec79e43bb36e8d6376e955094f0d7587f83053dc3e364eb269009e  /tmp/vampire-Linux-X64.zip" | sha256sum -c - \
    && python3 -c 'import pathlib, zipfile; zipfile.ZipFile("/tmp/vampire-Linux-X64.zip").extract("vampire", "/tmp")' \
    && install -m 0755 /tmp/vampire /usr/local/bin/vampire \
    && rm -f /tmp/vampire /tmp/vampire-Linux-X64.zip \
    && vampire --version

# Pre-build the utility/mathlib libraries of google-deepmind/formal-conjectures@c89247af,
# sharing /opt/erdos-lean/.lake/packages (identical Mathlib v4.33.1 manifest) so offline
# original-environment source-to-lock equivalence checks elaborate verbatim upstream imports.
RUN git clone https://github.com/google-deepmind/formal-conjectures.git /opt/formal-conjectures \
    && cd /opt/formal-conjectures \
    && git checkout c89247afe68cdf3755a9692eb633ebe893216408 \
    && mkdir -p .lake \
    && ln -s /opt/erdos-lean/.lake/packages .lake/packages \
    && lake build FormalConjecturesUtil \
    && python3 -c 'import hashlib, json, pathlib; p=pathlib.Path("/opt/formal-conjectures"); print(json.dumps({"formal_conjectures_commit": "c89247afe68cdf3755a9692eb633ebe893216408", "lean_toolchain": (p/"lean-toolchain").read_text().strip(), "lake_manifest_sha256": hashlib.sha256((p/"lake-manifest.json").read_bytes()).hexdigest()}, sort_keys=True))' > /opt/formal-conjectures-version.json \
    && chmod -R a+rX /opt/formal-conjectures /opt/formal-conjectures-version.json

# Phase 5B-1: Build additive offline LeanHammer v4.33.0 (Hammer, Duper, lean-auto, Aesop, Smt,
# Zipperposition, cvc5) in /opt/erdos-hammer keeping /opt/erdos-lean untouched.
RUN apt-get update && apt-get install -y --no-install-recommends unzip \
    && rm -rf /var/lib/apt/lists/* \
    && mkdir -p /opt/erdos-hammer \
    && printf 'leanprover/lean4:v4.33.1\n' > /opt/erdos-hammer/lean-toolchain \
    && printf 'name = "erdos_hammer_433"\ndefaultTargets = ["ErdosHammer"]\n\n[[require]]\nname = "Hammer"\ngit = "https://github.com/JOSHCLUNE/LeanHammer"\nrev = "4ea7423c387e7ecbc1613c8357cc974dc17e94d2"\n\n[[lean_lib]]\nname = "ErdosHammer"\n' > /opt/erdos-hammer/lakefile.toml \
    && printf 'import Hammer\nimport Auto\nimport Duper\nimport Aesop\n' > /opt/erdos-hammer/ErdosHammer.lean \
    && cd /opt/erdos-hammer \
    && lake update \
    && lake build Hammer Auto Duper ErdosHammer \
    && chmod -R a+rX /opt/erdos-hammer \
    && python3 -c 'import hashlib, json, pathlib; hm=pathlib.Path("/opt/erdos-hammer/lake-manifest.json"); print(json.dumps({"lean_toolchain": "leanprover/lean4:v4.33.1", "lean_hammer_commit": "4ea7423c387e7ecbc1613c8357cc974dc17e94d2", "hammer_manifest_sha256": hashlib.sha256(hm.read_bytes()).hexdigest()}, sort_keys=True))' > /opt/erdos-lean-phase5b-versions.json \
    && chmod a+r /opt/erdos-lean-phase5b-versions.json

# Phase 5B-2: Install Boost headers/program_options/graph for pinned SMS v2.2.0 and compile
# pinned Kissat rel-4.0.4, march_cu (CnC), and SMS (smsg) keeping Lean/Mathlib/Hammer untouched.
RUN apt-get update && apt-get install -y --no-install-recommends \
    libboost-dev \
    libboost-graph-dev \
    libboost-program-options-dev \
    && rm -rf /var/lib/apt/lists/*

RUN git clone https://github.com/arminbiere/kissat.git /tmp/kissat \
    && cd /tmp/kissat \
    && git checkout 8af8e56f174b778aef3aa45af9f739b2a5f492c2 \
    && ./configure \
    && make -j"$(nproc)" \
    && install -m 0755 build/kissat /usr/local/bin/kissat \
    && rm -rf /tmp/kissat \
    && kissat --version

RUN git clone https://github.com/marijnheule/CnC.git /tmp/cnc \
    && cd /tmp/cnc \
    && git checkout 705b60c6491ef2b61988b3ce6ac674be1b90571d \
    && cd march_cu \
    && make -j"$(nproc)" CFLAGS="-O3 -fno-strict-aliasing -Wall -DNDEBUG -fcommon" \
    && install -m 0755 march_cu /usr/local/bin/march_cu \
    && rm -rf /tmp/cnc

RUN git clone https://github.com/markirch/sat-modulo-symmetries.git /tmp/sms \
    && cd /tmp/sms \
    && git checkout 0f53aae5aa053287bbf15adeee563fc29ce02bd9 \
    && ./build-and-install.sh --build-only \
    && install -m 0755 build/src/smsg /usr/local/bin/smsg \
    && rm -rf /tmp/sms

RUN python3 -c 'import hashlib, json, pathlib, subprocess; \
    sha = lambda p: hashlib.sha256(pathlib.Path(p).read_bytes()).hexdigest(); \
    print(json.dumps({ \
        "kissat_tag": "rel-4.0.4", \
        "kissat_commit": "8af8e56f174b778aef3aa45af9f739b2a5f492c2", \
        "kissat_version": subprocess.check_output(["kissat", "--version"], text=True).strip(), \
        "kissat_sha256": sha("/usr/local/bin/kissat"), \
        "march_cu_commit": "705b60c6491ef2b61988b3ce6ac674be1b90571d", \
        "march_cu_sha256": sha("/usr/local/bin/march_cu"), \
        "sms_tag": "v2.2.0", \
        "sms_commit": "0f53aae5aa053287bbf15adeee563fc29ce02bd9", \
        "smsg_sha256": sha("/usr/local/bin/smsg"), \
    }, indent=2, sort_keys=True))' > /opt/erdos-phase5b2-solver-versions.json \
    && chmod a+r /opt/erdos-phase5b2-solver-versions.json

# Phase 5B-3: Install pinned PARI/GP (2.15.4) and GAP (4.12.1 + SmallGroups/PrimGrp/TransGrp)
# keeping Lean/Mathlib/Hammer and Phase 5B-2 native binaries untouched.
RUN apt-get update && apt-get install -y --no-install-recommends \
    pari-gp=2.15.4-2.1build1 \
    gap=4.12.1-2build2 \
    gap-smallgrp=1.5.3-1 \
    gap-primgrp=3.4.4-1 \
    gap-transgrp=3.6.5-1 \
    && rm -rf /var/lib/apt/lists/* \
    && python3 -c 'import hashlib, json, pathlib, subprocess; \
        sha = lambda p: hashlib.sha256(pathlib.Path(p).read_bytes()).hexdigest(); \
        gap_ver = subprocess.check_output(["gap", "-q", "-A", "-r", "--nointeract", "-c", "Print(GAPInfo.Version, \"\\n\"); QUIT;"], text=True).strip(); \
        print(json.dumps({ \
            "pari_gp_pkg": "pari-gp=2.15.4-2.1build1", \
            "gp_version": subprocess.check_output(["gp", "--version-short"], text=True).strip(), \
            "gp_sha256": sha("/usr/bin/gp"), \
            "gap_pkg": "gap=4.12.1-2build2", \
            "gap_smallgrp_pkg": "gap-smallgrp=1.5.3-1", \
            "gap_primgrp_pkg": "gap-primgrp=3.4.4-1", \
            "gap_transgrp_pkg": "gap-transgrp=3.6.5-1", \
            "gap_version": gap_ver, \
            "gap_wrapper_sha256": sha("/usr/bin/gap"), \
            "gap_kernel_sha256": sha("/usr/lib/x86_64-linux-gnu/gap/gap"), \
        }, indent=2, sort_keys=True))' > /opt/erdos-phase5b3-solver-versions.json \
    && chmod a+r /opt/erdos-phase5b3-solver-versions.json

# Python packages: /opt/venv is synced from corvis-math's uv.lock with --locked, so the
# lock is the one record of every version, and make check
# proves with uv sync --locked --check that this image matches the lock of the tree it
# checks. Last in the image, so a lock change rebuilds only these layers.
COPY --from=ghcr.io/astral-sh/uv:0.13.17@sha256:8378047194bd6f361220fb1a9af9cebb3f348ae967f2c7d5997d47fc3dd64fe9 /uv /usr/local/bin/uv
ENV UV_PROJECT_ENVIRONMENT=/opt/venv \
    UV_PYTHON=/usr/bin/python3 \
    UV_PYTHON_DOWNLOADS=never \
    UV_NO_CACHE=1
COPY --from=python-lock pyproject.toml uv.lock /opt/erdos-python/
RUN cd /opt/erdos-python \
    && uv sync --locked --no-install-project \
    && chmod -R a+rX /opt/venv /opt/erdos-python

RUN python3 -c 'import hashlib, importlib.metadata, json, pathlib, shutil, subprocess; vpath = shutil.which("vampire"); print(json.dumps({"highspy_version": importlib.metadata.version("highspy"), "nauty_geng": shutil.which("nauty-geng") is not None, "nauty_labelg": shutil.which("nauty-labelg") is not None, "vampire_version": subprocess.check_output(["vampire", "--version"], text=True).strip(), "vampire_sha256": hashlib.sha256(pathlib.Path(vpath).read_bytes()).hexdigest() if vpath else None}, sort_keys=True))' > /opt/erdos-solver-versions.json

# Record exact pinned tool versions inside the container image
RUN python3 - <<'EOF' > /opt/erdos-tool-versions.json
import json, subprocess, hashlib, pathlib
import flint, z3, pydantic

def run(cmd: list[str]) -> str:
    return subprocess.check_output(cmd, text=True, stderr=subprocess.STDOUT).strip()

manifest_path = pathlib.Path("/opt/erdos-lean/lake-manifest.json")
manifest_sha256 = hashlib.sha256(manifest_path.read_bytes()).hexdigest()
toolchain = pathlib.Path("/opt/erdos-lean/lean-toolchain").read_text().strip()

versions = {
    "base_image": "ubuntu:24.04@sha256:168a88cc61bdd95c8f871e3903d4e0a525e340c2b28a70dadd6d1503ecc7c391",
    "lean_toolchain": toolchain,
    "lean_version": run(["lean", "--version"]),
    "lake_version": run(["lake", "--version"]),
    "lake_manifest_sha256": manifest_sha256,
    "cadical_version": run(["cadical", "--version"]),
    "cadical_tag": "rel-3.1.0",
    "drat_trim_commit": "2e3b2dc0ecf938addbd779d42877b6ed69d9a985",
    "z3_cli_version": run(["z3", "--version"]),
    "z3_python_version": z3.get_version_string(),
    "python_flint_version": flint.__version__,
    "pydantic_version": pydantic.__version__,
    "lean4checker_available": False,
    "lean4checker_note": "Upstream leanprover/lean4checker master is on v4.29.0-rc8 (no v4.33.1 release as of 2026-12-12); kernel verification uses clean Lean v4.33.1 compilation + verifier-controlled wrapper + #print axioms + static bypass audit.",
}
print(json.dumps(versions, indent=2, sort_keys=True))
EOF

LABEL corvis.prune.keep="true"
WORKDIR /workspace
CMD ["/bin/bash"]

FROM verifier AS leansms

RUN /opt/elan/bin/elan toolchain install leanprover/lean4:v4.24.0-rc1 \
    && git clone https://github.com/leansolving/leansms.git /opt/leansms \
    && cd /opt/leansms \
    && git checkout 8fa708e4c8a00a8951dadc5c0f68863d057fcfab \
    && test "$(git rev-parse HEAD^{tree})" = "362320787de778bd273ae0973fe7f6bf3613aa80" \
    && export PATH="/opt/elan/toolchains/leanprover--lean4---v4.24.0-rc1/bin:${PATH}" \
    && /opt/elan/toolchains/leanprover--lean4---v4.24.0-rc1/bin/lake exe cache get \
    && /opt/elan/toolchains/leanprover--lean4---v4.24.0-rc1/bin/lake build LeanSMS LeanSMS.Theorems.MurtySimonGeneral murty-simon-generate \
    && rm -rf /opt/leansms/.git \
    && python3 -c 'import json; print(json.dumps({ \
        "tool": "leansms", \
        "upstream_commit": "8fa708e4c8a00a8951dadc5c0f68863d057fcfab", \
        "upstream_tree": "362320787de778bd273ae0973fe7f6bf3613aa80", \
        "lean_version": "leanprover/lean4:v4.24.0-rc1", \
        "spdx_license": "Apache-2.0", \
    }, indent=2, sort_keys=True))' > /opt/erdos-graph-tool-version.json \
    && chmod -R a+rX /opt/elan/toolchains/leanprover--lean4---v4.24.0-rc1 /opt/leansms /opt/erdos-graph-tool-version.json

WORKDIR /workspace
CMD ["/bin/bash"]

FROM verifier AS flag-algebras

RUN /opt/elan/bin/elan toolchain install leanprover/lean4:v4.27.0 \
    && git clone https://github.com/taeyool/lean-flag-algebras-release.git /opt/flag-algebras \
    && cd /opt/flag-algebras \
    && git checkout 439d3e64e02ff044a5e8b2b01937f8d7f36c84b6 \
    && test "$(git rev-parse HEAD^{tree})" = "7749976b045bd1b9f5a0e6d4e9b50a0e480e2af5" \
    && export PATH="/opt/elan/toolchains/leanprover--lean4---v4.27.0/bin:${PATH}" \
    && lake exe cache get \
    && lake build LeanFlagAlgebras.Automation.FlagCertificate \
    && lake build LeanFlagAlgebras.Flagmatic.Mantel \
    && rm -rf /opt/flag-algebras/.git \
    && python3 -c 'import json; print(json.dumps({ \
        "tool": "flag_algebras", \
        "upstream_commit": "439d3e64e02ff044a5e8b2b01937f8d7f36c84b6", \
        "upstream_tree": "7749976b045bd1b9f5a0e6d4e9b50a0e480e2af5", \
        "lean_version": "leanprover/lean4:v4.27.0", \
        "spdx_license": "Apache-2.0", \
    }, indent=2, sort_keys=True))' > /opt/erdos-graph-tool-version.json \
    && chmod -R a+rX /opt/elan/toolchains/leanprover--lean4---v4.27.0 /opt/flag-algebras /opt/erdos-graph-tool-version.json

WORKDIR /workspace
CMD ["/bin/bash"]

FROM verifier AS lrat-catcher

RUN /opt/elan/bin/elan toolchain install leanprover/lean4:v4.37.0 \
    && git clone https://github.com/leansolving/lrat-catcher.git /opt/lrat-catcher \
    && cd /opt/lrat-catcher \
    && git checkout 6b1b7ded2d3c36a3f04a07611fb59752097e384e \
    && test "$(git rev-parse HEAD^{tree})" = "8e42cb47110924a831f7ea1821328269249ed6ed" \
    && PATH="/opt/elan/toolchains/leanprover--lean4---v4.37.0/bin:${PATH}" /opt/elan/toolchains/leanprover--lean4---v4.37.0/bin/lake build LRATCatcher \
    && git clone https://github.com/leansolving/leansms.git /tmp/leansms-src \
    && cd /tmp/leansms-src \
    && git checkout 8fa708e4c8a00a8951dadc5c0f68863d057fcfab \
    && test "$(git rev-parse HEAD^{tree})" = "362320787de778bd273ae0973fe7f6bf3613aa80" \
    && mkdir -p /opt/leansms-examples \
    && cp -a examples/murty_simon_n5 examples/turan_n7_c4_m13 /opt/leansms-examples/ \
    && cp -a LICENSE /opt/leansms-examples/LICENSE \
    && rm -rf /opt/lrat-catcher/.git /tmp/leansms-src \
    && python3 -c 'import hashlib, importlib.metadata, json, pathlib, subprocess; \
        root = pathlib.Path("/opt/lrat-catcher"); \
        lic = root / "LICENSE"; \
        ex_lic = pathlib.Path("/opt/leansms-examples/LICENSE"); \
        du = int(subprocess.check_output(["du", "-sb", str(root)], text=True).split()[0]); \
        print(json.dumps({ \
            "tool": "lrat_catcher", \
            "upstream_repo": "https://github.com/leansolving/lrat-catcher", \
            "upstream_commit": "6b1b7ded2d3c36a3f04a07611fb59752097e384e", \
            "upstream_tree": "8e42cb47110924a831f7ea1821328269249ed6ed", \
            "lean_version": "leanprover/lean4:v4.37.0", \
            "spdx_license": "MIT", \
            "license_sha256": hashlib.sha256(lic.read_bytes()).hexdigest(), \
            "examples_upstream_commit": "8fa708e4c8a00a8951dadc5c0f68863d057fcfab", \
            "examples_upstream_tree": "362320787de778bd273ae0973fe7f6bf3613aa80", \
            "examples_license_sha256": hashlib.sha256(ex_lic.read_bytes()).hexdigest(), \
            "size_bytes": du, \
            "highspy_version": importlib.metadata.version("highspy"), \
        }, indent=2, sort_keys=True))' > /opt/erdos-graph-tool-version.json \
    && chmod -R a+rX /opt/elan /opt/lrat-catcher /opt/leansms-examples /opt/erdos-graph-tool-version.json

WORKDIR /workspace
CMD ["/bin/bash"]

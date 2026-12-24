# Lean toolchain only. Lean is pinned by SHA-256; the project itself is mounted at run time.
FROM debian:bookworm-slim@sha256:8fc23199a66929a35c183c2592c022cd5a99f07fd512fc0e1b9cee4b7329fe2c
ARG LEAN_VERSION=4.37.1
RUN apt-get update && apt-get install -y --no-install-recommends ca-certificates curl zstd && rm -rf /var/lib/apt/lists/*
RUN set -eu; \
  case "$(uname -m)" in \
    aarch64) f=lean-${LEAN_VERSION}-linux_aarch64.tar.zst; h=58a922df91f3ffb084639f0cacc2cf370716c520a41d26c2a4da7e22fc31078f ;; \
    x86_64)  f=lean-${LEAN_VERSION}-linux.tar.zst; h=dd354d8f12414de3ca9c53290c70c38f4272bd6d6c9b659da24fd3438873bea1 ;; \
    *) echo "unsupported architecture"; exit 1 ;; \
  esac; \
  curl -fsSL --retry 3 -o /tmp/lean.tar.zst "https://github.com/leanprover/lean4/releases/download/v${LEAN_VERSION}/$f"; \
  echo "$h  /tmp/lean.tar.zst" | sha256sum -c -; \
  mkdir -p /opt/lean; tar --zstd -xf /tmp/lean.tar.zst -C /opt/lean --strip-components 1; rm /tmp/lean.tar.zst
ENV PATH=/opt/lean/bin:$PATH
RUN useradd -m -u 1000 lean
USER lean
WORKDIR /work

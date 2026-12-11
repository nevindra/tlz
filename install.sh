#!/bin/sh
# Installs tlz from its GitHub releases:
#
#   curl -fsSL https://raw.githubusercontent.com/nevindra/tlz/main/install.sh | sh
#
# TLZ_INSTALL_DIR  where to put tlz (default: ~/.local/bin)
# TLZ_VERSION      a release such as 0.1.0 (default: the latest)
#
# Later, `tlz update` replaces it with the latest release.
set -eu

repo=nevindra/tlz
dir=${TLZ_INSTALL_DIR:-$HOME/.local/bin}
version=${TLZ_VERSION:-latest}

fail() {
    echo "tlz install: $*" >&2
    exit 1
}

case $(uname -s) in
    Linux) os=linux ;;
    Darwin) os=macos ;;
    *) fail "no release for $(uname -s); build from source: https://github.com/$repo" ;;
esac
case $(uname -m) in
    x86_64 | amd64) arch=x86_64 ;;
    arm64 | aarch64) arch=aarch64 ;;
    *) fail "no release for $(uname -m); build from source: https://github.com/$repo" ;;
esac
asset=tlz-$os-$arch

if [ "$version" = latest ]; then
    url=https://github.com/$repo/releases/latest/download
else
    url=https://github.com/$repo/releases/download/v${version#v}
fi

fetch() {
    if command -v curl >/dev/null 2>&1; then
        curl -fsSL -o "$2" "$1"
    elif command -v wget >/dev/null 2>&1; then
        wget -q -O "$2" "$1"
    else
        fail "needs curl or wget"
    fi
}

sha256() {
    if command -v sha256sum >/dev/null 2>&1; then
        sha256sum "$1" | cut -d' ' -f1
    elif command -v shasum >/dev/null 2>&1; then
        shasum -a 256 "$1" | cut -d' ' -f1
    else
        fail "needs sha256sum or shasum to check the download"
    fi
}

tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

echo "downloading $asset ($version)..."
fetch "$url/$asset" "$tmp/tlz" || fail "cannot download $url/$asset"
fetch "$url/SHA256SUMS" "$tmp/SHA256SUMS" || fail "cannot download $url/SHA256SUMS"
want=$(awk -v a="$asset" '$2 == a { print $1 }' "$tmp/SHA256SUMS")
[ -n "$want" ] || fail "SHA256SUMS has no line for $asset"
[ "$(sha256 "$tmp/tlz")" = "$want" ] || fail "the download does not match SHA256SUMS"

mkdir -p "$dir"
chmod 755 "$tmp/tlz"
mv "$tmp/tlz" "$dir/tlz"
echo "installed $("$dir/tlz" version) in $dir/tlz"

case ":$PATH:" in
    *":$dir:"*) ;;
    *) echo "add $dir to your PATH, e.g.: export PATH=\"$dir:\$PATH\"" ;;
esac
if ! command -v zig >/dev/null 2>&1; then
    echo "optional: with Zig 0.17.1 in PATH, tlz compiles big state spaces to native code (https://ziglang.org/download/)"
fi

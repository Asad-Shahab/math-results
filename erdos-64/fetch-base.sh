#!/bin/sh
set -eu
cd "$(dirname "$0")"
tmp=$(mktemp)
trap 'rm -f "$tmp"' EXIT
curl -fLsS 'https://raw.githubusercontent.com/AGT-Kulak/smallRegGirthGraphs/8031c913c757ff2504e307c14faa063c79716785/genLifts/data/graphs/cage/n936_k3_g16.g6' -o "$tmp"
test "$(git hash-object "$tmp")" = ba62a0fafeb60306776c113c9705d12115f50ed4
cp "$tmp" f6-14040/base.g6

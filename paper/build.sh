#!/bin/sh
# Build main.pdf with tectonic or pdflatex and record build metadata.
set -e
cd "$(dirname "$0")"
rm -f build.json
python3 -I score.py > /dev/null
if command -v "${TECTONIC:-tectonic}" >/dev/null 2>&1; then
  "${TECTONIC:-tectonic}" -X compile --keep-logs main.tex
else
  PDFLATEX="${PDFLATEX:-pdflatex}"
  if ! command -v "$PDFLATEX" >/dev/null 2>&1 && [ -x /Library/TeX/texbin/pdflatex ]; then
    PDFLATEX=/Library/TeX/texbin/pdflatex
  fi
  "$PDFLATEX" -interaction=nonstopmode main.tex >/dev/null
  "$PDFLATEX" -interaction=nonstopmode main.tex >/dev/null
  "$PDFLATEX" -interaction=nonstopmode main.tex >/dev/null
fi
pages=$(LC_ALL=C sed -n 's/.*Output written on .*(\([0-9]*\) page.*/\1/p' main.log | tail -1)
if command -v sha256sum >/dev/null 2>&1; then
  sum=$(sha256sum main.tex | cut -d' ' -f1)
else
  sum=$(shasum -a 256 main.tex | awk '{print $1}')
fi
printf '{"tex": "%s", "pages": %s}\n' "$sum" "$pages" > build.json
rm -f main.aux main.out main.blg main.toc
python3 -I score.py

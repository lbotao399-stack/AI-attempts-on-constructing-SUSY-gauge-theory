#!/bin/sh
# Build main.pdf with tectonic and record what was built.
set -e
cd "$(dirname "$0")"
python3 -I score.py > /dev/null
${TECTONIC:-tectonic} -X compile --keep-logs main.tex
pages=$(sed -n 's/.*Output written on .*(\([0-9]*\) page.*/\1/p' main.log | tail -1)
sum=$(sha256sum main.tex | cut -d' ' -f1)
printf '{"tex": "%s", "pages": %s}\n' "$sum" "$pages" > build.json
rm -f main.log main.aux main.out main.blg
python3 -I score.py

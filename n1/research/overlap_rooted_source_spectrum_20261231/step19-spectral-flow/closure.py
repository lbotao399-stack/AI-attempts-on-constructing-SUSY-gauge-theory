from pathlib import Path
import re,sys
root=Path(sys.argv[1]); build=root/'.lake/build/lib/lean'
done=set(); missing=[]
def visit(p):
    if p in done:return
    done.add(p)
    if (build/(p+'.olean')).exists() or (Path(sys.argv[2])/(p+'.olean')).exists():return
    text=(root/(p+'.lean')).read_text()
    for line in text.splitlines():
        if (a:=re.match(r'^(?:public )?import (Mathlib\.[A-Za-z0-9_.]+)',line)):visit(a.group(1).replace('.','/'))
    missing.append(p)
for p in sys.argv[3:]:visit(p.replace('.','/'))
print('\n'.join(missing))

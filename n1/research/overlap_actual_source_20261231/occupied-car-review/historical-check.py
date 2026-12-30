from pathlib import Path
import json,subprocess
h=Path(__file__).resolve().parent.parent/'occupied-car';r=h/'../../candidate';m='79291abedfb9487f0611b92140a3ba7b2ec7365b'
g=lambda *a:subprocess.check_output(['git','-C',str(r),*a])
entries=json.loads((h/'HISTORICAL_PINS.json').read_text())+json.loads((h/'INDEX_PINS.json').read_text())
for v in entries:
 b=g('show',m+':'+v['path']); assert g('rev-parse',m+':'+v['path']).decode().strip()==v['blob']
 assert (h/'historical'/(v['module']+'.lean.txt')).read_bytes()==b
 print(v['module'],v['blob'],'exact')
print(len(entries),'historical source records verified')

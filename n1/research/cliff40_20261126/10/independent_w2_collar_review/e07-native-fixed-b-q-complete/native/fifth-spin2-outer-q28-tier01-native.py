from pathlib import Path
from hashlib import sha256
import os
Q28_TIER=int(os.environ['Q28_TIER'])
assert Q28_TIER in (0,1)
p=Path('fifth-spin2-outer-q28-native.py')
assert sha256(p.read_bytes()).hexdigest()=='62843481b63c0512af96a051031640af01ce35f97444b4f0419d3c09c13f5bc2'
s=p.read_text().replace("['groups'][3]","['groups']["+str(Q28_TIER)+"]")
exec(compile(s,str(p),'exec'),globals())

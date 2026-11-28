from pathlib import Path
from hashlib import sha256
p=Path('fifth-spin2-conditional-w-native-patch.py')
assert sha256(p.read_bytes()).hexdigest()=='b0f9544a8c4c4523d91c090328a30c2933f16802fb72e328181c9fd2868b20fe'
s=p.read_text().replace('fifth-spin2-conditional-w-native-final.json','fifth-spin2-conditional-w-separated-final.json')
exec(compile(s,str(p),'exec'),globals())

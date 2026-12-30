from pathlib import Path
import os
w=Path(__file__).resolve().parent
p=(w/'../../step16-prep/owner/project').resolve()
local=w/'lib'; count=0
for lib,ns in ((p/'.lake/packages/mathlib/.lake/build/lib/lean','Mathlib'),(p/'.lake/build/lib/lean','Paper'),(p/'.lake/build/lib/lean','YM')):
 for f in (lib/ns).rglob('*'):
  if not f.is_file():continue
  if not (f.name.endswith('.olean') or f.name.endswith('.olean.private') or f.name.endswith('.olean.server') or f.name.endswith('.ir')):continue
  out=local/f.relative_to(lib)
  if out.exists() or out.is_symlink():continue
  out.parent.mkdir(parents=True,exist_ok=True)
  out.symlink_to(os.path.relpath(f.resolve(),out.parent.resolve()))
  count+=1
print(f'{count} read-only reference symlinks (no copied cache bytes)')

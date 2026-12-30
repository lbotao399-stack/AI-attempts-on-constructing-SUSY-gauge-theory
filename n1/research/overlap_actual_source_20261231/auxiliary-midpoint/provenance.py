from pathlib import Path
import subprocess, hashlib
D=Path(__file__).resolve().parent
repo=D.parent.parent/'candidate'
old='21aa7de783c808e53c3dddec4750dd5d67189279'
main='18d7a830358f7ff2000460fe08fa192d3bf68301'
base='n1/research/mass_gap_u05_twisted_vacuum_20261230/'
docs={
 'PR2089-actual-native-varying-midpoint-crossing-operator-source-for-Paper-Step18-dec30.md':'n1/research/native_referee_trajectory_sector_packet105_20261230/',
 'ActualHeatHalfWord432.lean':'n1/research/native_referee_trajectory_sector_packet105_20261230/',
 'PR2089-actual-magnetic-Wilson-heat-complex-half-word-Gram-extension-referee-Step18-dec30.md':'n1/research/native_referee_linear_gaussian_packet104_20261230/'}
def cat(rev,path): return subprocess.check_output(['git','-C',str(repo),'show',f'{rev}:{path}'])
n=0
for f in sorted((D/'source').iterdir()):
    if f.name in docs:
        assert f.read_bytes()==cat(main,docs[f.name]+f.name)
    else:
        assert f.read_bytes()==cat(old,base+f.name)==cat(main,base+f.name)
        n+=1
assert (D/'ActualHeatHalfWord432.lean').read_bytes()==(D/'source/ActualHeatHalfWord432.lean').read_bytes()
assert not subprocess.check_output(['git','-C',str(repo),'diff','--name-only',old,main,'--',base])
print(f"{n} native original source copies match BOTH cited 21aa7de and latest 18d7a830 exactly; entire native source-directory diff empty. ActualHeatHalfWord432 byte-identical and three latest referee sources verified.")

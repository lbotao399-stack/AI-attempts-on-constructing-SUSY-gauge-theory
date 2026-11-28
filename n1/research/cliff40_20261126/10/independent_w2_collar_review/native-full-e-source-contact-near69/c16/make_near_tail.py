from pathlib import Path
s=Path('native48_orbit_shell_sixth_remainder.cpp').read_text().replace('int main(int argc,char**argv){','int main(int argc,char**argv){')
s=s.replace('for(int j=0;j<5;j++){','for(int j=0;j<(p==0?3:5);j++){')
Path('native48_orbit_shell_sixth_near_tail.cpp').write_text(s)
for n in [125,131]:
 x=Path(f'native48_orbit_shell_sixth_remainder_input_{n}.txt').read_text().splitlines()
 assert len(x)==n+11
 Path(f'native48_orbit_shell_sixth_near_tail_input_{n}.txt').write_text('\n'.join(x[:n+1]+x[n+3:])+'\n')

from pathlib import Path
s=Path('native48_orbit_shell_sixth_hinge.cpp').read_text().replace('assert(h==4&&b==2)','assert(h==2&&b==4)')
assert s.rstrip().endswith('}')
s=s.rstrip()[:-1]+r"""
 for(int h:{6,8})for(int l=0;l<=3;l++){
   auto q=kern(h,l,I(3)/I(5),I(3)/I(5),I(4)/I(5),I(4)/I(5));
   cout<<"P"<<h<<","<<l<<","<<q.a.a<<","<<q.a.b<<","<<q.b.a<<","<<q.b.b<<endl;
 }
}
"""
Path('native48_orbit_shell_sixth_interface84_front.cpp').write_text(s)
for n in [125,131]:
 p=Path(f'native48_orbit_shell_sixth_hinge_input_{n}.txt').read_text().splitlines()
 assert len(p)==n+2 and p[-1]=='4 2 7 1 7 1'
 p[-1]='2 4 7 1 7 1 7 1 7 1'
 Path(f'if84-front-{n}.txt').write_text('\n'.join(p)+'\n')

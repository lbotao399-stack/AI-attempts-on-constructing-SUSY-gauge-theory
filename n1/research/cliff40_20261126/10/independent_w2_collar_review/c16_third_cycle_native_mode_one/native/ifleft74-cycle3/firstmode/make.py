from pathlib import Path
R=Path('ifleft74-cycle3'); P=R/'firstmode'
s=(R/'profile.inc').read_text()
s=s.replace('P49 arm0(I w,I r,I tau){','P49 arm1(I w,I r,I tau){')
s=s.replace('vector<K> s{{c[24],I(48)*c[24]}}','vector<K> s{{I(24)*c[24],I(24*48)*c[24]}}')
s=s.replace('for(int j=23;j>=0;j--)','for(int j=23;j>=1;j--)')
s=s.replace('{c[j],I(2*j)*c[j]}','{I(j)*c[j],I(2*j*j)*c[j]}')
s=s.replace('P49 out;copy(s.begin(),s.end(),out.begin());return out;','''s=mul2(s,D);
 P49 out;for(int j=0;j<49;j++)out[j]=size(s[j],r*(I(1)-sq(tau)));return out;''')
s=s.replace('P25 b{};z=I(1);','P25 b{};z=r/I(3);')
s=s.replace('{z,I(2*j)*z}','{z,I(1+2*j)*z}')
s=s.replace('(2*j+2)*(2*j+3)','(2*j+2)*(2*j+5)')
s=s.replace('auto z=arm0(','auto z=arm1(')
s=s.replace('kern(6,0,','kern(6,1,')
(P/'first.inc').write_text(s)
s=(R/'direct.cpp').read_text()
s=s.replace('kern(6,0,','kern(6,1,').replace('xfer(0,v,','xfer(1,v,')
(P/'direct.cpp').write_text(s)

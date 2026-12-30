'use strict';
const check=(v,m)=>{if(!v)throw Error(m)};
const vec=(x,a)=>x.map((v,k)=>v+(k===a?1:0));
const key=x=>x.join(',');
const sites=[0,1,2,3];
let prior;
for(const R of [1,2,3,4]){
 const L=2*(R+2), pts=new Set(), links=new Set(); let boxes=0;
 for(let mask=0;mask<16;mask++){
  const lo=sites.map(a=>(R+2)*((mask>>a)&1));
  const all=new Set(), box=new Set(); const occ=new Set();
  const p=lo.slice();
  function visit(i){
   if(i===4){box.add(key(p));all.add(key(p));for(const a of sites){
     const m=p.map((x,j)=>x-(a===j?1:0)); all.add(key(m));all.add(key(vec(p,a)));
     occ.add(key(m)+':'+a);occ.add(key(p)+':'+a);
   }return;}
   for(let j=1;j<=R;j++){p[i]=lo[i]+j;visit(i+1);}
  }
  visit(0);
  check(box.size===R**4,'core cardinality');
  check(occ.size===4*(R**4+R**3),'active link cardinality');
  for(const x of all){check(!pts.has(x),'overlap of halos');pts.add(x);}
  for(const e of occ){check(!links.has(e),'overlap of conditional link sets');links.add(e);}
  boxes++;
 }
 check(boxes===16,'box count');
 check(pts.size<=L**4,'halo packing');
}
// pi < 22/7 gives pi*sqrt(20) < 15 using integers only.
check(20*22**2<15**2*7**2,'Dirichlet sine constant');
// sqrt(2)+3 < 9/2, so 1+E/m_+ + E^2/(epsilon m_+) < 26.
check(2*4<3**2 && 4+18+81<26*4,'corner metric constant');
// Count periodic Fourier shells for the massive Green diagonal bound.
for(let N=2;N<=64;N++){
 const M=Math.floor(N/2);let a=0;
 for(let r=1;r<=M;r++){
  const s=(2*r+1)**4-(2*r-1)**4;
  check(s===64*r**3+16*r&&s<=80*r**3,'shell count');
  a+=80*r;
 }
 check(a<=20*N*N,'diagonal constant');
}

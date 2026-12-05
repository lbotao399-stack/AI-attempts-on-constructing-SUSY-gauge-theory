console.log((()=>{
"use strict";
const P=1009;
const mod=x=>((x%P)+P)%P;
function pow(a,n){let z=1;for(;n;n>>=1,a=mod(a*a))if(n&1)z=mod(z*a);return z}
const inv=a=>pow(a,P-2);
const I=[1,0,0,0], neg=q=>q.map(x=>mod(-x)), star=q=>[q[0],...neg(q.slice(1))];
function Q(a,b){let [w,x,y,z]=a,[r,s,t,u]=b;return [w*r-x*s-y*t-z*u,w*s+x*r+y*u-z*t,w*t-x*u+y*r+z*s,w*u+x*t-y*s+z*r].map(mod)}
const rot=(a,q)=>Q(Q(a,q),star(a)), e=i=>Array.from({length:4},(_,j)=>+(i===j)),
 v=(a,b)=>a.map((x,i)=>(x+b[i]+9)%9), n=a=>a.map(x=>-x);
const xA=[0,0,0,0], xB=[4,4,4,4], axes=[0,1,2,3], key=(x,d)=>x.join(",")+":"+d;
const links=new Map(), set=(x,d,q)=>links.set(key(x,d),q), get=(x,d)=>links.get(key(x,d))??I;
const pla=(x,d,f)=>Q(Q(Q(get(x,d),get(v(x,e(d)),f)),star(get(v(x,e(f)),d))),star(get(x,f)));
const inc=(x,d)=>axes.filter(f=>f!==d).flatMap(f=>[[x,d,f],[v(x,n(e(f))),d,f]]);
const tests=[], eq=(a,b)=>{if(JSON.stringify(a)!==JSON.stringify(b))throw Error(a+" != "+b);tests.push(1)};
const rat=(x,d)=>mod(x*inv(d));
const rr=[rat(99,101),rat(20,101),0,0];
eq(Q(rr,star(rr)),I);
set(xA,1,rr);set(xB,1,neg(I));
const sum=(x,d)=>mod(inc(x,d).map(([p,i,j])=>pla(p,i,j)[0]).reduce((s,t)=>s+t,0));
const fq=[[1,0,0,0],[0,1,0,0],[0,0,1,0],[0,0,0,1],[rat(3,5),rat(4,5),0,0],[rat(5,13),0,rat(12,13),0],[rat(8,17),rat(3,17),rat(6,17),rat(14,17)]];
fq.pop();fq.push([rat(5,7),rat(2,7),rat(4,7),rat(2,7)]); // norm (25+4+16+4)/49=1
for(const a of fq)for(const b of fq){
 eq(Q(a,star(a)),I);eq(Q(b,star(b)),I);
 set(xA,0,a);set(xB,0,b);
 eq(sum(xA,0),mod(5*a[0]+Q(a,star(rr))[0]));
 eq(sum(xB,0),mod(4*b[0]));
 for(let g of [I,e(1),e(2),e(3)]){set(xB,0,rot(g,b));eq(sum(xB,0),mod(4*b[0]));eq(sum(xA,0),mod(5*a[0]+Q(a,star(rr))[0]));}
 // Orbit average of every equivariant color-vector-valued polynomial must vanish.
 for(let z of fq){let r=[I,e(1),e(2),e(3)].map(g=>rot(g,z));eq([1,2,3].map(i=>mod(r.reduce((s,t)=>s+t[i],0))),[0,0,0]);}
}

const Rb=neg([rat(99,101),0,rat(20,101),0]);
eq(Q(Rb,star(Rb)),I);
set(xB,1,Rb);
for(const a of fq)for(const b of fq){
  for(const ga of [I,e(1)])for(const gb of [I,e(2)]){
    set(xA,0,rot(ga,a));set(xB,0,rot(gb,b));
    eq(sum(xA,0),mod(5*a[0]+Q(a,star(rr))[0]));
    eq(sum(xB,0),mod(5*b[0]+Q(b,star(Rb))[0]));
  }
  // Orthogonal projections onto the fixed subspace of each actual symmetry.
  const aa=rot(e(1),a).map((x,i)=>mod((x+a[i])*inv(2)));
  const bb=rot(e(2),b).map((x,i)=>mod((x+b[i])*inv(2)));
  eq([aa[2],aa[3],bb[1],bb[3]],[0,0,0,0]);
  eq(mod([1,2,3].reduce((z,i)=>z+aa[i]*bb[i],0)),0);
}
return tests.length;})());
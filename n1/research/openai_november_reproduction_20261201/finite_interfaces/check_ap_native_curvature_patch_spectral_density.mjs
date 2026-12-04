import assert from 'node:assert/strict';
const p=65537,mod=a=>((a%p)+p)%p;
const pw=(x,n)=>{let z=1;for(;n;n>>=1,x=mod(x*x))if(n&1)z=mod(x*z);return z};
const inv=x=>pw(mod(x),p-2);
const C=(a,b,c,d)=>[a,b,c,d].map(mod);
const I=C(1,0,0,0);
const qi=([a,b,c,d])=>C(a,-b,-c,-d);
const qm=([a,b,c,d],[e,f,g,h])=>C(a*e-b*f-c*g-d*h,a*f+b*e+c*h-d*g,a*g-b*h+c*e+d*f,a*h+b*g-c*f+d*e);
const coord=(x,i)=>x.map((v,j)=>v+(Math.abs(i)-1===j?Math.sign(i):0));
const key=(x,d)=>Math.abs(37*x[0]+53*x[1]+71*x[2]+19*d+x[0]*x[1]*13);
const link=(x,d)=>{if(d<0)return qi(link(coord(x,d),-d));
 const k=key(x,d), a=k%11-5,b=k%7-3,c=k%13-6, n=a*a+b*b+c*c, u=inv(1+n);
 return C((1-n)*u,2*a*u,2*b*u,2*c*u);};
const origin=[0,0,0], mix=x=>[0,1,2].flatMap(i=>Array(Math.abs(x[i])).fill((i+1)*Math.sign(x[i])));
const prod=(x,path)=>{let q=I;for(const d of path){q=qm(q,link(x,d));x=coord(x,d);}return [x,q]};
const abs1=x=>x.reduce((a,b)=>a+Math.abs(b),0);
let count=0,last=0,max=0;
for(let a=-5;a<=5;a++)for(let b=-5;b<=5;b++)for(let c=-5;c<=5;c++){
 const x=[a,b,c],path=mix(x);if(abs1(x)>5)continue;
 for(let i=1;i<=3;i++){
  const y=coord(x,i),now=[...path,i];let total=I,n=0;
  for(let k=now.length-2;k>=0&&Math.abs(now[k])>i;k--){
   const j=now[k], [v,g]=prod(origin,now.slice(0,k));
   const face=prod(v,[j,i,-j,-i])[1];
   const old=prod(origin,now)[1];
   [now[k],now[k+1]]=[i,j];
   const next=prod(origin,now)[1];
   const conjugated=qm(qm(g,face),qi(g));
   assert.deepEqual(qm(conjugated,next),old);
   total=qm(total,conjugated);
   for(const pt of [v,coord(v,i),coord(v,j),coord(coord(v,i),j)])assert.ok(abs1(pt)<=Math.max(abs1(x),abs1(y)));
   n++;count+=5;
  }
  const base=prod(origin,mix(y))[1], norm=prod(origin,now)[1], raw=prod(origin,[...path,i])[1];
  assert.deepEqual(norm,base);assert.deepEqual(qm(raw,qi(base)),total);
  assert.equal(n,x.slice(i).reduce((s,v)=>s+Math.abs(v),0));count+=3;last+=n;max=Math.max(max,n);
 }
}
console.log({count,commutations:last,max,native:"SU2 signed modular path identities"});

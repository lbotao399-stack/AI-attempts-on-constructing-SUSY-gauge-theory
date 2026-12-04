const r=(a,b=1)=>[BigInt(a),BigInt(b)], add=([a,b],[c,d])=>[a*d+b*c,b*d], sub=([a,b],[c,d])=>[a*d-b*c,b*d], mul=([a,b],[c,d])=>[a*c,b*d], div=([a,b],[c,d])=>[a*d,b*c], cmp=([a,b],[c,d])=>a*d-b*c, sq=x=>mul(x,x), cube=x=>mul(x,sq(x));
const Z=r(0), O=r(1);
let seed=2903;const rnd=n=>(seed=(Math.imul(seed,1664525)+1013904223)>>>0)%n;
const threshold=r(336,775),ratio=r(576,49), tang=mul(r(3,2),threshold), slope=div(cube(tang),sub(tang,threshold));
const phi=h=>cmp(h,threshold)<=0n?Z:cmp(h,tang)<0n?mul(slope,sub(h,threshold)):cube(h);
let checks=0, positive=0;
const ck=x=>{if(!x)throw Error('native separated arc identity');checks++;};
for(let j=0;j<4096;j++){
 const p=80+rnd(40), u=[1+rnd(92),1+rnd(92),1+rnd(92)], t=u.reduce((s,x)=>s+x*x,0), num=[Math.abs(p*p-t),...u.map(v=>2*p*v)].map(BigInt), den=BigInt(p*p+t);if(num.includes(0n))continue;
 const y=num.map(v=>r(v,den)), x=y.map(sq);
 ck(cmp(x.reduce(add,Z),O)===0n);
 let Ua=Z,B=Z,C=Z;
 for(let i=0;i<2;i++)for(let l=2;l<4;l++){
  const a=x[i],b=x[l], z=r(1+rnd(11)), h=div(mul(r(2),mul(y[i],y[l])),add(y[i],y[l]));
  const m=mul(z,add(mul(a,y[l]),mul(b,y[i]))), pin=mul(r(2),mul(z,mul(a,b)));
  const raw=mul(z,mul(mul(a,b),add(a,b))), outside=cmp(a,mul(ratio,b))>0n||cmp(b,mul(ratio,a))>0n;
  ck(cmp(mul(h,m),pin)===0n);
  ck(cmp(mul(cube(h),m),raw)<=0n);
  if(outside)ck(cmp(h,threshold)<=0n);
  ck(cmp(mul(phi(h),m),outside?Z:raw)<=0n);
  Ua=add(Ua,m);B=add(B,pin);if(!outside)C=add(C,raw);
 }
 const pband=mul(Ua,phi(div(B,Ua)));
 ck(cmp(pband,C)<=0n);
 if(cmp(pband,Z)>0n)positive++;
}
if(positive===0)throw Error('missing exercised positive certificates');
console.log({checks,positive});

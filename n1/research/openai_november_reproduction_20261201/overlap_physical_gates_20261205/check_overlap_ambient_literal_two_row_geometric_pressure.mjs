const add=(v,k)=>v.map((x,i)=>x+(i===Math.abs(k)-1?Math.sign(k):0));
const E=(v,k)=>[...(k<0?add(v,k):v),Math.abs(k)].join(',');
const EPath=(x,P)=>P.map(k=>{const e=E(x,k);x=add(x,k);return e;});
const clover=(x,a,b)=>[
 [a,b,-a,-b],[b,-a,-b,a],[-a,-b,a,b],[-b,a,b,-a]
].flatMap(P=>EPath(x,P));
let n=0;const ok=x=>{if(!x)throw Error("exact fixture "+n);++n;};
for(const dims of [6,8,10,12,14,16,18]){
 const seen=new Set();
 for(let j=1;j<dims;j+=3)for(let k=1;k<dims;k+=3)for(let l=1;l<dims;l+=3)for(let t=1;t<dims;t+=3){
  const x=[j,k,l,t],A=clover(x,1,2),B=clover(x,1,3),pivot=E(add(x,1),2);
  ok(A.filter(e=>e===pivot).length===1);
  ok(B.filter(e=>e===pivot).length===0);
  const st=new Set(A.concat(B));for(const link of st){ok(!seen.has(link));seen.add(link);}
 }
}
const p=1009,mod=x=>(x%p+p)%p;
const inv=x=>{let r=1;for(let b=p-2;b;b>>=1,x=mod(x*x))if(b&1)r=mod(r*x);return r;};
const M=([a,b,c,d],[e,f,g,h])=>[a*e-b*f-c*g-d*h,a*f+b*e+c*h-d*g,a*g-b*h+c*e+d*f,a*h+b*g-c*f+d*e].map(mod);
const V=(u,i)=>{let a=[1-u*u,0,0,0];a[i]=2*u;return a.map(x=>mod(x*inv(mod(1+u*u))));};
const dot=(a,b)=>mod(a.reduce((s,x,i)=>s+x*b[i],0));
for(let u=1;u<=19;u++)for(let v=2;v<=23;v++){
 const L=V(u,1+u%3),R=V(v,1+v%3);
 const cols=[0,1,2,3].map(i=>M(M(L,[0,1,2,3].map(j=>+(i===j))),R));
 for(let i=0;i<4;i++)for(let j=0;j<4;j++)ok(dot(cols[i],cols[j])===+(i===j));
}
console.log(n+" exact literal stencil incidence, disjoint packing, and Haar-coordinate algebra checks");

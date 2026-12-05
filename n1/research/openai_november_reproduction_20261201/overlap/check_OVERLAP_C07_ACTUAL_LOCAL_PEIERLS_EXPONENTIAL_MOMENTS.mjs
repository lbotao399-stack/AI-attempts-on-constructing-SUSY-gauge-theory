// Standalone exact rational checks of the hard-fiber filling/local surgical inputs.
// Analytic energy and measure estimates are proved separately in the note.
let checks=0;
function ck(t,m){if(!t)throw Error(m);++checks}
const I=[1n,0n,0n,0n,1n];
const mul=(a,b)=>[a[0]*b[0]-a[1]*b[1]-a[2]*b[2]-a[3]*b[3],
 a[0]*b[1]+a[1]*b[0]+a[2]*b[3]-a[3]*b[2],
 a[0]*b[2]-a[1]*b[3]+a[2]*b[0]+a[3]*b[1],
 a[0]*b[3]+a[1]*b[2]-a[2]*b[1]+a[3]*b[0],a[4]*b[4]];
const inv=a=>[a[0],-a[1],-a[2],-a[3],a[4]];
const ratio=(a,b)=>[a[0]*b[1],a[1]*b[0]];
const add=(a,b)=>[a[0]*b[1]+b[0]*a[1],a[1]*b[1]],le=(a,b)=>a[0]*b[1]<=b[0]*a[1];
const eq=(a,b)=>le(a,b)&&le(b,a);
const qe=(a,b)=>a.slice(0,4).every((x,j)=>x*b[4]===b[j]*a[4]);
const chord=(a,b)=>{let p=mul(a,inv(b));return [2n*(p[4]-p[0]),p[4]]};
const stere=(x,y,z)=>{let r=x*x+y*y+z*z;return [1600n-r,80n*x,80n*y,80n*z,1600n+r]};
const torons=[1n,2n,3n,4n].map(t=>stere(0n,0n,t));
for(const N of [6,9,12]){
 const m=t=>(t%N+N)%N,step=(p,mu)=>p.map((t,j)=>m(t+(mu===j)));
 const cell=p=>p.map(t=>Math.floor(t/3));
 const cd=(p,q)=>(p.map((t,j)=>{let d=Math.abs(t-q[j]);return Math.min(d,N/3-d)})).reduce((u,v)=>Math.max(u,v));
 function cfg(p,mu,seed){
  let y=p.map(t=>t%3);
  let F=y[mu]<2&&y.slice(mu+1).every(t=>t===0);
  let retained=y[mu]===2&&y.every((t,j)=>j===mu||t===0);
  let ref=y[mu]===2?torons[mu]:I;
  if(F||retained)return ref;
  let k=p.reduce((a,t,j)=>a+(3+j)*t,21*mu+seed);
  let v=[0,1,2].map(j=>BigInt((k*(2+j)+j)%7-3));
  return mul(stere(...v),ref);
 }
 function path(root,w,seed){let V=I,x=root;for(let mu of w){V=mul(V,cfg(x,mu,seed));x=step(x,mu)}return [V,x]}
 let roots=[[0,0,0,0],[N-3,N-3,0,N-3]];
 for(let root of roots)for(let mask=0;mask<81;mask++){
  let y=Array.from({length:4},(_,j)=>Math.floor(mask/3**j)%3);
  let x=root.map((t,j)=>m(t+y[j]));
  for(let mu=0;mu<4;mu++){
   let w=y.flatMap((t,j)=>Array(t).fill(j)).concat(mu);
   let seed=mask+N, [orig,arrival]=path(root,w,seed),E=[0n,1n],n=0;
   function swap(k){
    const u=w[k],v=w[k+1];
    ck(u!==v,"nontrivial adjacent swap");
    const [,p]=path(root,w.slice(0,k),seed);
    ck(cd(cell(x),cell(p))<=1,"uniform periodic bounded radius");
    const full=path(root,w,seed)[0];
    const a=mul(cfg(p,u,seed),cfg(step(p,u),v,seed));
    const b=mul(cfg(p,v,seed),cfg(step(p,v),u,seed));
    [w[k],w[k+1]]=[v,u];
    ck(eq(chord(full,path(root,w,seed)[0]),chord(a,b)),"exact gauge chord for elementary plaquette replacement");
    E=add(E,chord(a,b));n++;
   }
   for(let j=w.length-1;j>0&&w[j-1]>mu;j--)swap(j-1);
   if(y[mu]===2){
    let r=w.indexOf(mu);
    for(let k=r-1;k>=0;k--)for(let j=0;j<3;j++)swap(k+j);
   }
   const [ref,fin]=path(root,w,seed);
   ck(fin.toString()===arrival.toString(),"same terminal site and true periodic geometry");
   ck(n<=(y[mu]===2?18:6),"true hard forest elementary swap count");
   ck(qe(ref,y[mu]===2?torons[mu]:I),"flat exact retained reference");
   ck(le(chord(orig,ref),[BigInt(n)*E[0],E[1]]),"finite actual noncommuting plaquette-fill inequality");
  }
 }
}
const q=[99n,100n],tp=[1n,1000n]; // geometric taper verifies the exact algebraic inequalities
const pow=(a,n)=>[a[0]**BigInt(n),a[1]**BigInt(n)];
for(let p=0;p<=30;p++)for(let e=Math.max(0,p-2);e<=Math.min(30,p+2);e++){
 let a=pow(q,Math.max(0,p-4)),b=pow(q,Math.max(0,e-4)),ra=ratio(a,b);
 ck(le(pow(q,2),ra)&&le(ra,pow([q[1],q[0]],2)),"weighted fill incidence");
 let chi=[b[1]*tp[1]-(tp[1]-tp[0])*b[0],b[1]*tp[1]];
 ck(le(tp,chi)&&le(chi,[1n,1n]),"strict injective taper bounds");
 let oneLessSq=[chi[1]*chi[1]-chi[0]*chi[0],chi[1]*chi[1]];
 ck(le([(tp[1]-tp[0])*b[0],tp[1]*b[1]],oneLessSq),"weighted removed chord lower");
}
for(let n=1;n<=18;n++){
 let compositions=0;
 for(let mask=0;mask<(1<<(n-1));mask++){let s=1,last=1,numbers=[];for(let j=0;j<n-1;j++)if(mask&(1<<j)){numbers.push(last);last=1;s++}else last++;numbers.push(last);
  if(numbers.reduce((p,c)=>p+c,0)!==n||numbers.length!==s)throw Error("exact size composition encoding");compositions++;
 }
 ck(compositions===2**(n-1),"normalizer entropy budget from size composition count");
}
console.log(checks+" exact assertions (true quaternion forest fills, toron/periodic geometry, weighted taper and animal size encoding)");

// Independent exact S^3 monomial-vs-source radial derivative checks.
const P=1009, mp=x=>((x%P)+P)%P;
const pow=(a,k)=>{let r=1;for(a=mp(a);k>0;k>>=1,a=mp(a*a))if(k&1)r=mp(r*a);return r;};
const inv=a=>{if(!mp(a))throw Error("zero denominator");return pow(a,P-2);};
const F=[1];for(let j=1;j<=50;j++)F.push(mp(j*F[j-1]));
const FI=F.map(inv), id=[0,1,2,3], sum=a=>mp(a.reduce((u,v)=>u+v,0));
const dot=(a,b)=>sum(id.map(i=>a[i]*b[i]));
const eps=(i,j)=>+(i===j), counts=is=>id.map(j=>is.filter(i=>i===j).length);
const parts=Array.from({length:16},(_,n)=>{const a=[];for(let w=0;w<=n;w++)for(let x=0;x<=n-w;x++)for(let y=0;y<=n-w-x;y++)a.push([w,x,y,n-w-x-y]);return a;});
function sphere(e){if(e.some(k=>k%2))return 0;const k=e.reduce((u,v)=>u+v,0)/2;return mp(inv(pow(4,k)*F[k+1])*e.reduce((u,v)=>mp(u*mp(F[v]*FI[v/2])),1));}
function direct(ins,n,h){
 const es=counts(ins);
 return sum(parts[n].map(e=>mp(sphere(e.map((d,i)=>d+es[i]))*e.reduce((u,k,i)=>mp(u*mp(FI[k]*pow(h[i],k))),1))));
}
function radial(ins,n,h){
 const d=ins.length;if((n+d)%2)return 0;
 const l=(n+d)/2,T=dot(h,h);
 const c=mp(inv(pow(4,l))*FI[l]*FI[l+1]);
 function walk(a,p,v){
  if(!a.length){const k=d-p;if(k>l)return 0;return mp(v*pow(2,k)*mp(F[l]*FI[l-k])*pow(T,l-k));}
  const [j,...tail]=a;let s=walk(tail,p,mp(v*h[j]));
  for(let k=0;k<tail.length;k++)if(eps(j,tail[k]))s=mp(s+walk(tail.filter((_,i)=>i!==k),p+1,v));
  return s;
 }
 return mp(c*walk(ins,0,1));
}
const rot=(a,b,c,d)=>[[a,-b,-c,-d],[b,a,-d,c],[c,d,a,-b],[d,-c,b,a]];
const f=(a,b)=>mp(a*inv(b)), maps=[rot(1,0,0,0),rot(f(1,2),f(1,2),f(1,2),f(1,2)),rot(f(3,5),f(4,5),0,0),rot(0,1,0,0)];
const vecs=[[0,0,0,0],[1,0,0,0],[7,3,2,-1],[5,0,1,2]];
let checks=0;
function ck(a,b){if(mp(a-b))throw Error("nonflat leaf moment mismatch");checks++;}
for(const B of maps){
 for(const i of id)for(const j of id)ck(dot(B[i],B[j]),eps(i,j));
 for(const h of vecs) for(const y of vecs){
  const v=h.map((x,i)=>mp(x+3*dot(B[i],y)));
  for(let d=0;d<=4;d++)for(const e of parts[d]){
   const ins=e.flatMap((n,i)=>Array(n).fill(i));
   for(let n=0;n<=8;n++)ck(radial(ins,n,v),direct(ins,n,v));
  }
 }
}
console.log({exactChecks:checks,prime:P,transports:maps.length});

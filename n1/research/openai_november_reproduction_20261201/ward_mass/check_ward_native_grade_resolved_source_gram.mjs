import assert from 'node:assert/strict';
let count=0, strict=0;
function elementary(x){let a=[1n,...x.map(()=>0n)];for(const v of x)for(let k=x.length;k>0;k--)a[k]+=v*a[k-1];return a}
const lists=[];
for(let a=0;a<7;a++)for(let b=a;b<7;b++)for(let c=b;c<7;c++)for(let d=c;d<7;d++)lists.push([a,b,c,d].map(BigInt));
for(const x of lists)for(const q of lists){
 let s=0n, ok=true;
 for(let i=0;i<x.length;i++){s+=q[i]-x[i];if(s<0n)ok=false;}
 if(!ok)continue;
 const ux=elementary(x), uq=elementary(q);
 for(let i=0;i<ux.length;i++){assert(uq[i]>=ux[i]);if(uq[i]>ux[i])strict++;count++}
}
const sq=x=>x*x;
for(let a=0n;a<13n;a++)for(let b=a+1n;b<16n;b++)for(const [c,s,d] of [[3n,4n,5n],[5n,12n,13n],[8n,15n,17n]])for(let t=0n;t<9n;t++){
 const den=2n*d*d;
 // Q=(X+RXR^T)/2 + t*(1,2)(1,2)^T, and then double both eigenvalues for skew pairing.
 const Q11=(a*d*d+c*c*a+s*s*b)+den*t,Q22=(b*d*d+s*s*a+c*c*b)+den*4n*t;
 const Q12=c*s*(a-b)+den*2n*t;
 const tr=Q11+Q22,det=Q11*Q22-Q12*Q12;
 assert(tr>=(a+b)*den);assert(det>=a*b*sq(den));count+=2;
 assert(Q12!==0n);count++;
}
for(let n=1;n<=9;n++)for(let e=1;e<=17;e++){
 const x=Array.from({length:n},(_,i)=>BigInt((i+e)*(i+e))),p=elementary(x),S=x.reduce((u,v)=>u+v,0n);let f=1n;
 for(let k=1;k<=n;k++){f*=BigInt(k);assert(f*p[k]<=S**BigInt(k));count++}
}
console.log({count,strict,scope:'paired weak-supermajorization; noncommuting rotated 2x2 plus PSD; inverse-grade trace bound'});

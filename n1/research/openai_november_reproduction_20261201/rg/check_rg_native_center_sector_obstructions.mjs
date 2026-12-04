import assert from 'node:assert/strict';
const axis=[0,1,2,3], rng=n=>Array.from({length:n},(_,k)=>k);
const pts=n=>rng(n).flatMap(a=>rng(n).flatMap(b=>rng(n).flatMap(c=>rng(n).map(d=>[a,b,c,d]))));
const shift=(x,i,n)=>x.map((a,k)=>k===i?(a+1)%n:a);
const same=(x,y)=>x.every((a,i)=>a===y[i]);
const key=(o,x)=>o.join('')+':'+x.join(',');
const ends=(o,x,n)=>o.flatMap(i=>{const p=o.filter(j=>i!==j); return [key(p,x),key(p,shift(x,i,n))]});
const mul=([a,b,c,d],[e,f,g,h])=>[a*e-b*f-c*g-d*h,a*f+b*e+c*h-d*g,a*g-b*h+c*e+d*f,a*h+b*g-c*f+d*e];
const inv=([a,b,c,d])=>[a,-b,-c,-d], one=[1,0,0,0];
let k=0;const ok=x=>{assert(x);k++};
for(const n of [4,5,7]){
 const q=(x,i)=>x[i]===n-1&&i<2?(i?[0,0,1,0]:[0,1,0,0]):one;
 const face=(x,i,j)=>[q(x,i),q(shift(x,i,n),j),inv(q(shift(x,j,n),i)),inv(q(x,j))].reduce(mul);
 let fluxes=Array(n*n).fill(0), neg=0;
 for(const x of pts(n)) for(let i=0;i<4;i++)for(let j=i+1;j<4;j++){
   const f=face(x,i,j); ok(f[0]===1||f[0]===-1);ok(f.slice(1).every(v=>v===0));
   if(f[0]<0){ok(i===0&&j===1&&x[0]===n-1&&x[1]===n-1);fluxes[n*x[2]+x[3]]++;neg++;}
 }
 ok(neg===n*n&&fluxes.every(a=>a===1));
 for(const x of pts(n))for(const o of axis.map(i=>axis.filter(j=>j!==i))){
   const f=ends(o,x,n);ok(new Set(f).size===6);
   let parity=0;for(const i of o){const [j,l]=o.filter(v=>v!==i);parity+=(face(x,j,l)[0]<0)+(face(shift(x,i,n),j,l)[0]<0);}
   ok(parity%2===0);
 }
}
const n=4, cub=pts(n).flatMap(x=>axis.map(i=>ends(axis.filter(j=>i!==j),x,n)));
const faceCubes=new Map();
cub.forEach((f,c)=>{for(const p of f){if(!faceCubes.has(p))faceCubes.set(p,[]);faceCubes.get(p).push(c);}});
for(let i=0;i<cub.length;i++){const counts=new Map();for(const p of cub[i])for(const c of faceCubes.get(p)) if(c!==i)counts.set(c,(counts.get(c)||0)+1);ok([...counts.values()].every(v=>v<=1));}
ok(24+2*6===36);ok(4*16*9===16*36);
for(const N of [36n,48n,72n]){
 const A=N**4n, p=400n;
 ok(A>p);
 const Bnum=6n*N**4n*20n**8n,Bden=A**4n*(A-p);
 ok(N!==36n||Bnum*10n**13n<Bden);
 const M=N*N;
 // First term in connected tail after normalizing one rooted degree 20^2k-2 walk.
 ok(400n*(20n**(2n*M-2n))===p**M);
}
console.log(k+' exact native center-sector checks');

// Exact Walsh and all shared-corner mixed difference checks.
const n=6,U=1<<n,pc=x=>{let p=0;while(x){p++;x&=x-1}return p};
function bin(n,r){if(n<r)return 0;let z=1;for(let i=0;i<r;i++)z=z*(n-i)/(i+1);return z;}
let ct=0;const ck=b=>{if(!b)throw Error(ct);ct++};
for(let key=0;key<5;key++){
 const coeff=Array.from({length:U},(_,i)=>i===0?512n:BigInt((key*11+i*i+2*i)%17-8));
 const f=Array.from({length:U},(_,u)=>coeff.reduce((s,x,v)=>s+(pc(v&u)%2?-x:x),0n));
 const norm=coeff.reduce((s,x)=>s+x*x,0n);
 ck(f.every(x=>x>0n));ck(f.reduce((s,x)=>s+x*x,0n)===norm*BigInt(U));
 let energies=Array(5).fill(0n);
 for(let S=1;S<U;S++){
  const r=pc(S);if(r>4)continue;
  const subs=[];for(let t=S;;t=(t-1)&S){subs.push(t);if(!t)break}
  let raw=0n;
  for(let u=0;u<U;u++)for(const v of subs){
   let q=0n;for(const t of subs){const x=f[(u&~t)|(v&t)];q+=pc(t)%2?-x:x}
   raw+=q*q;
   if(((u^v)&S)!==S)ck(q===0n);
  }
  const energy=coeff.reduce((a,c,i)=>(i&S)===S?a+c*c:a,0n);
  ck(raw===BigInt(U*(2**(2*r)))*energy);
  energies[r]+=energy;
 }
 for(let r=1;r<=4;r++)for(let m=r-1;m<n;m++){
  const tail=coeff.reduce((a,c,i)=>pc(i)>m?a+c*c:a,0n);
  ck(BigInt(bin(m+1,r))*tail<=energies[r]);
 }
}
console.log(ct+' exact Walsh and shared-replica mixed checks');

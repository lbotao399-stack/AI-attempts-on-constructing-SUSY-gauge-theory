// Exact polynomial matching signs for ordered even groups.
import assert from 'node:assert/strict';
const evalPf=(A,ids)=>ids.length===0?1n:ids.slice(1).reduce((s,j,k)=>s+(k%2?-1n:1n)*A[ids[0]][j]*evalPf(A,ids.slice(1).filter(x=>x!==j)),0n);
function poly(A,groups,ids){
 const G=groups.at(-1),out=new Map(),ex=Array(G).fill(0);
 const add=(js,w)=>{
   if(!js.length){const k=ex.join(',');out.set(k,(out.get(k)??0n)+w);return;}
   const i=js[0];
   js.slice(1).forEach((j,h)=>{
     const a=groups[i],b=groups[j],v=A[i][j];if(!v)return;
     for(let q=a;q<b;q++)ex[q]++;
     add(js.slice(1).filter(x=>x!==j),w*v*(h%2?-1n:1n));
     for(let q=a;q<b;q++)ex[q]--;
   });
 };
 add(ids,1n);
 return out;
}
let n=0;
for(let s=0;s<1024;s++){
 const G=3+s%3, groups=Array.from({length:2*G},(_,i)=>i>>1), N=groups.length;
 const A=Array.from({length:N},()=>Array(N).fill(0n));
 for(let i=0;i<N;i++)for(let j=i+1;j<N;j++)A[i][j]=-(A[j][i]=BigInt((i*671+j*997+s*(i+j+1))%13-6));
 const pin=groups.map((_,i)=>i).sort((i,j)=>((i*71+s*(1+i*i))%101)-((j*71+s*(1+j*j))%101)).slice(0,2+2*(s%3));
 const rem=groups.map((_,i)=>i).filter(i=>!pin.includes(i)), d=poly(A,groups,rem);
 const radius=Array.from({length:G-1},(_,i)=>BigInt(2+(s+i)%4));let value=0n;
 for(const [str,w] of d){ if(!w)continue;const ex=str.split(',').map(Number);
   for(let j=0;j<G-1;j++) assert.equal(ex[j]%2,pin.filter(i=>groups[i]<=j).length%2);
   value+=w*ex.reduce((p,e,i)=>p*radius[i]**BigInt(e),1n);
 }
 const weighted=A.map((r,i)=>r.map((x,j)=>x*radius.slice(Math.min(groups[i],groups[j]),Math.max(groups[i],groups[j])).reduce((a,b)=>a*b,1n)));
 assert.equal(value,evalPf(weighted,rem));n++;
}
console.log(n+' exact multicut cofactor polynomials');

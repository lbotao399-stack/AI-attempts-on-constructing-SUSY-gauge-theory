const add=(...a)=>Array.from({length:Math.max(...a.map(p=>p.length))},(_,i)=>a.reduce((s,p)=>s+(p[i]??0n),0n));
const mul=(a,b)=>{const r=Array(a.length+b.length-1).fill(0n);a.forEach((v,i)=>b.forEach((w,j)=>r[i+j]+=v*w));return r};
const scal=(a,s)=>a.map(x=>x*s);
const diff=a=>a.length<2?[0n]:a.slice(1).map((v,i)=>v*BigInt(i+1));
const X=a=>mul([1n,0n,-1n],diff(a));
const bin=(n,k)=>{let s=1n;for(let i=1;i<=k;i++)s=s*BigInt(n-i+1)/BigInt(i);return s};
const haar=p=>{const n=(p.length-1)>>1;return p.reduce((s,v,i)=>{if(i&1)return s;const k=i>>1;return s+v*bin(2*k,k)/BigInt(k+1)*4n**BigInt(n-k)},0n)};
const M=[0n,-3n];
let checks=0;
for(let i=0;i<2048;i++){
 const wx=[7n,BigInt(i%11-5),BigInt((i>>3)%3)],w=mul(wx,wx);
 const a=[BigInt(i%9-4),BigInt(i%7+1)];const b=[BigInt(i%29-14),BigInt(i%5-2),1n];
 const p=mul(a,b), P=b, c=BigInt(i%13-6);const F=add(P,scal(p,-c));
 const lhs=add(mul(w,X(F)),mul(X(w),F),mul(M,mul(w,F)));
 if(haar(lhs)!==0n)throw Error('signed Haar cofactor divergence');
 checks++;
 const clean=add(mul(p,X(P)),scal(mul(P,X(p)),-1n));
 const expected=scal(mul(mul(b,b),X(a)),-1n);
 if(add(clean,scal(expected,-1n)).some(x=>x!==0n))throw Error('undivided score derivative');
 checks++;
}
console.log(checks+' exact SU(2) Haar/cofactor checks passed');

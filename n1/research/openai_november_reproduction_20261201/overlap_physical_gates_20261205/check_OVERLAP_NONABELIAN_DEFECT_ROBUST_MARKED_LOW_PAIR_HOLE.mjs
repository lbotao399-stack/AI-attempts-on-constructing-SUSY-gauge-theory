const P=65537n,m=x=>(x%P+P)%P;
const pow=(x,n)=>{let y=1n;for(;n;n>>=1n,x=m(x*x))if(n&1n)y=m(y*x);return y};const inv=x=>pow(m(x),P-2n);
const tr=A=>A[0].map((_,i)=>A.map(r=>r[i]));
const mm=(A,B)=>A.map(r=>tr(B).map(c=>m(r.reduce((s,x,i)=>s+x*c[i],0n))));
const add=(A,B)=>A.map((r,i)=>r.map((x,j)=>m(x+B[i][j])));
const scl=(A,t)=>A.map(r=>r.map(x=>m(x*t)));
const skew=(n,f)=>Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>i===j?0n:i<j?m(f(i,j)):m(-f(j,i))));
const rk=(u,v)=>u.map((x,i)=>u.map((y,j)=>m(x*v[j]-v[i]*y)));
function pf(A){
 const all=(1<<A.length)-1, memo=new Map([[0,1n]]);
 function go(mask){if(memo.has(mask))return memo.get(mask);let i=0;while(!(mask>>i&1))i++;
  const rest=mask^(1<<i);let r=0n,sign=1n;for(let j=i+1;j<A.length;j++)if(rest>>j&1){r=m(r+sign*A[i][j]*go(rest^(1<<j)));sign=-sign;}
  memo.set(mask,r);return r;
 }
 return go(all);
}
let checks=0;
for(let w=1n;w<=110n;w++){
 const H=[[0n,2n,0n,0n],[-2n,0n,0n,0n],[0n,0n,0n,3n],[0n,0n,-3n,0n]];
 const Hi=[[0n,-inv(2n),0n,0n],[inv(2n),0n,0n,0n],[0n,0n,0n,-inv(3n)],[0n,0n,inv(3n),0n]];
 const A=skew(8,(i,j)=>w*BigInt(2*i+3*j+i*j+1)+BigInt(i*i+j));
 const B=Array.from({length:8},(_,i)=>Array.from({length:4},(_,j)=>m(w*w+BigInt(i*i+7*j+i*j))));
 const S=add(A,mm(mm(B,Hi),tr(B)));
 const Orig=A.map((r,i)=>r.concat(B[i])).concat(scl(tr(B),-1n).map((r,i)=>r.concat(H[i])));
 const u=Array.from({length:12},(_,i)=>m(w+BigInt(i*i+4*i))),v=Array.from({length:12},(_,i)=>m(2n*w+BigInt(i*i*i+i)));
 const UH=u.slice(8),VH=v.slice(8), Z=mm(Hi,tr(B));
 const low=(a,b)=>a.slice(0,8).map((x,i)=>m(x+b.reduce((s,y,j)=>s+y*Z[j][i],0n)));
 const UL=low(u,UH),VL=low(v,VH), L=rk(UL,VL), RH=rk(UH,VH);
 const lowCoeff=m(pf(add(S,L))-pf(S));
 const expected=m(pf(H)*lowCoeff+pf(S)*(pf(add(H,RH))-pf(H)));
 if(pf(Orig)!==m(pf(S)*pf(H))||m(pf(add(Orig,rk(u,v)))-pf(Orig))!==expected)throw Error("ordered Schur/source Pf");
 checks+=2;
 for(let z=0n;z<=12n;z++){
  const ZS=scl(S,z);
  if(m(pf(add(ZS,L))-pf(ZS))!==m(z*z*z*lowCoeff))throw Error("cubic versus quartic mark occupancy");
  if(pf(ZS)!==m(z**4n*pf(S)))throw Error("quartic");
  checks+=2;
 }
}
console.log(checks+" exact charged low Schur, marked cubic and quartic Pf identities");

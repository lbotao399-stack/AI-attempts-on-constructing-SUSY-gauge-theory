let ct=0; const ck=x=>{if(!x)throw Error(ct);ct++};
const I=n=>Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>BigInt(i===j)));
const adj=a=>a[0].map((_,i)=>a.map(row=>row[i]));
const add=(a,b)=>a.map((row,i)=>row.map((x,j)=>x+b[i][j]));
const sc=(t,a)=>a.map(row=>row.map(x=>t*x));
const sub=(a,b)=>add(a,sc(-1n,b));
const mul=(a,b)=>a.map(row=>b[0].map((_,j)=>row.reduce((s,x,k)=>s+x*b[k][j],0n)));
const com=(a,b)=>sub(mul(a,b),mul(b,a));
const tn=(a,b)=>a.flatMap(row=>b.map(row2=>row.flatMap(x=>row2.map(y=>x*y))));
const tr=a=>a.reduce((s,row,i)=>s+row[i],0n);
const eq=(a,b)=>{a.forEach((row,i)=>row.forEach((x,j)=>ck(x===b[i][j])))};
const X=[[0n,1n],[1n,0n]], Z=[[1n,0n],[0n,-1n]], E=I(2);
const gg=[[Z,E,E],[X,Z,E],[X,X,Z],[X,X,X]].map(z=>tn(tn(z[0],z[1]),z[2]));
const perm=(k,n)=>I(n).map((row,i)=>row.map((_,j)=>i===((k%2===0?j:-j)+Math.floor(k/2)+2*n)%n ? ((1<<(j%(n+1)))&k?-1n:1n):0n));
for(let k=0;k<31;k++){
 const n=3,F=I(8*n),G=gg.map(g=>tn(g,I(n))); 
 const t=Array.from({length:4},(_,i)=>tn(I(8),perm(k*(i+3)+7*i+2,n)));
 const l=t.map(T=>sub(sc(2n,F),add(T,adj(T)))); 
 const d=t.map(T=>sub(T,adj(T))),a=t.map(T=>sub(F,T));
 let M=sc(-2n,F);
 for(let i=0;i<4;i++)M=add(M,add(l[i],mul(G[i],d[i])));
 let R=sc(0n,F);
 for(let i=0;i<4;i++)for(let j=i+1;j<4;j++){
  const v=mul(adj(a[i]),com(a[i],l[j]));
  R=add(R,add(sc(2n,mul(mul(adj(a[i]),l[j]),a[i])),add(v,adj(v))));
  R=add(R,add(mul(G[j],com(l[i],d[j])),mul(G[i],com(l[j],d[i]))));
  R=sub(R,mul(mul(G[i],G[j]),com(d[i],d[j])));
 }
 eq(sub(mul(adj(M),M),sc(4n,F)),R);
 }
for(let k=0;k<64;k++){
 const n=4,F=I(n),V=perm(k,n),D2=add(F,V),B=perm(k+4,n).map((row,i)=>row.map((x,j)=>x+BigInt(!(i===j)))); 
 const S=add(F,mul(adj(B),B)),M=mul(V,S),R=sub(S,F);
 const J2=sub(sc(2n,F),adj(D2));
 const L2=add(sc(2n,F),add(M,adj(M)));
 eq(sc(2n,L2),sub(mul(mul(D2,add(F,S)),adj(D2)),mul(mul(adj(J2),R),J2)));
}
for(let d=1n;d<24n;d++)for(let m=1n;m<=d*d;m++){const q=Array.from({length:Number(m)},(_,i)=>BigInt(Math.ceil(Math.sqrt(i+1)))).reduce((a,b)=>a+b,0n);ck(9n*q*q>=4n*m*m*m)}
console.log(ct+" exact checks");
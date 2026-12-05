const p=1009,mod=x=>(x%p+p)%p,inv=x=>{if(!mod(x))throw Error('inverse');let z=1;for(let k=p-2;k;k>>=1,x=mod(x*x))if(k&1)z=mod(z*x);return z};
const add=(A,B,s=1)=>A.map((r,i)=>r.map((x,j)=>mod(x+s*B[i][j])));
const T=A=>A[0].map((_,j)=>A.map(r=>r[j]));
const M=(A,B)=>A.map(r=>B[0].map((_,j)=>mod(r.reduce((s,x,k)=>s+x*B[k][j],0))));
const I=[[1,0],[0,1]],df=(A)=>mod(A[0][0]*A[1][1]-A[0][1]*A[1][0]);
const V=A=>{const z=inv(df(A));return [[mod(z*A[1][1]),mod(-z*A[0][1])],[mod(-z*A[1][0]),mod(z*A[0][0])]];};
let n=0;const ok=z=>{if(!z)throw Error("exact assertion "+n);++n;};
for(let a=1;a<25;a++)for(let b=1;b<27;b++)for(let c=1;c<22;c++){
 const A=[[a*a,c*a*b],[mod(-c*a*b),b*b]];
 if(!df(A))continue;
 const G=V(A),z=inv(1+c*c);
 ok(mod(G[0][0]*a*a)===z);ok(mod(G[1][1]*b*b)===z);
 ok(mod(G[0][1]*a*b)===mod(-c*z));ok(mod(G[1][0]*a*b)===mod(c*z));
 const E=[[a,b],[mod(-b),c]];
 const dG=M(M(G,E),G).map(r=>r.map(x=>mod(-x)));
 ok(M(A,dG).every((r,i)=>r.every((x,j)=>mod(x+M(E,G)[i][j])===0)));
 const S=[[1,0],[0,p-1]],B=M(M(T(S),A),S),GG=V(B);
 const diff=add(G,GG,-1),by=M(M(G,add(B,A,-1)),GG);
 ok(diff.every((r,i)=>r.every((x,j)=>x===by[i][j])));
 ok(diff[0][1]===mod(2*G[0][1]));
 }
for(const b of [2,3,4,5,6]){
 const E=new Map();let len=0n,sw=0n,tot=0n;
 for(let i=0;i<b;i++)for(let j=0;j<b;j++)for(let k=0;k<b;k++)for(let l=0;l<b;l++){
  const x=[i,j,k,l],v=BigInt(1+((i+2*j+3*k+4*l)%7)),y=[0,0,0,0];sw+=v*v;tot+=v;
  for(let d=0;d<4;d++)for(let h=0;h<x[d];h++){
   const key=[d,...y].join(',');E.set(key,(E.get(key)??0n)+v);y[d]++;len+=v;
  }
 }
 const L=[...E.values()].reduce((s,x)=>s+x,0n);
 ok(L===len);ok(L<=BigInt(4*(b-1))*tot);
 ok(tot*tot<=BigInt(b**4)*sw);ok(L*L<=BigInt(16*(b-1)**2*b**4)*sw);
}
console.log(n+" exact original opposite-chiral block, phase transport, and rooted path-budget checks");

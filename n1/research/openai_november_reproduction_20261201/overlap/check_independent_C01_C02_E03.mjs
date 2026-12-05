// Independent reviewer exact checks, not a replacement for analytic uniform bounds.
let t=0;function ok(b){if(!b)throw Error("failed "+t);t++;}
const site=Array.from({length:81},(_,i)=>Array.from({length:4},(_,j)=>Math.floor(i/3**j)%3));
const mx=[0,0,0,0];let n=0, recv=Array.from({length:4},()=>new Set());
for(const x of site)for(let j=0;j<4;j++)if(x[j]<2){n++;const y=x.map((v,k)=>v+(k===j));ok(!recv[j].has(y.join()));recv[j].add(y.join());
const path=u=>u.flatMap((q,k)=>Array(q).fill(k));const v=path(x).concat(j),w=path(y);let swaps=0;
for(let k=v.length-1;k>0&&v[k-1]>v[k];k--){[v[k-1],v[k]]=[v[k],v[k-1]];swaps++;}
ok(v.join()===w.join()&&swaps===x.slice(j+1).reduce((a,b)=>a+b,0));mx[j]=Math.max(mx[j],swaps);}
ok(n===216&&mx.join()==="6,4,2,0");
ok(56*64<60*60);ok(15*24**2>16*23**2);
ok(17*600>9360);ok(41*171>7000);
ok(12321*8>32768*3);ok(707**2*2<1000**2);
const L=[[1,-1,0],[-1,2,-1],[0,-1,1]];
for(const [v,l] of [[[1,1,1],0],[[1,0,-1],1],[[1,-2,1],3]])for(let i=0;i<3;i++)ok(L[i].reduce((s,x,j)=>s+x*v[j],0)===l*v[i]);
for(let d=1n;d<=2000n;d++){
  ok((2n*d+1n)**4n<=81n*d**4n);
  ok(d**5n<=d*(d+1n)*(d+2n)*(d+3n)*(d+4n));
}
function sign(a,b){let p=0;for(let i=0;i<4;i++)if(a>>i&1)for(let j=0;j<i;j++)if(b>>j&1)p^=1;return p?-1n:1n;}
function pm(a,b,exterior=false){const ret=Array(16).fill(0n);for(let i=0;i<16;i++)for(let j=0;j<16;j++)if(!exterior||!(i&j))ret[i^j]+=sign(i,j)*a[i]*b[j];return ret;}
const basis=(i,c=1n)=>Array.from({length:16},(_,j)=>i===j?c:0n);
const plus=(a,b)=>a.map((x,i)=>x+b[i]), eq=(a,b)=>a.every((x,i)=>x===b[i]);
const planes=[[0,1],[0,2],[0,3],[1,2],[1,3],[2,3]];
for(let i=0;i<24;i++){
 const F=planes.map((_,j)=>BigInt((i*(j+3)+j*j+7)%19-9));
 const G=planes.map(([k,l],j)=>basis((1<<k)|(1<<l),F[j])).reduce(plus);
 const E=F.reduce((a,b)=>a+b*b,0n), p=2n*(F[0]*F[5]-F[1]*F[4]+F[2]*F[3]);
 ok(eq(pm(G,G),plus(basis(0,-E),basis(15,p))));
}
const C=[[0n,-1n,0n,0n],[1n,0n,0n,0n],[0n,0n,0n,1n],[0n,0n,-1n,0n]];
for(const F of [[3,4,5,6,7,8],[1,-2,2,-2,2,0],[1,2,3,0,0,0],[0,0,0,0,0,0]]){
 let W=Array(16).fill(0n),A=Array.from({length:4},()=>Array(4).fill(0n));planes.forEach(([i,j],k)=>{A[i][j]=BigInt(F[k]);A[j][i]=-A[i][j];W[1<<i|1<<j]=A[i][j]});
 const D=C.map(row=>A[0].map((_,j)=>-row.reduce((s,c,k)=>s+c*A[k][j],0n)));
 const e=plus(plus(W,basis(0)),basis(15,pm(W,W,true)[15]/2n));
 for(let i=0;i<4;i++)for(let j=0;j<4;j++){
 const l=D[i].map((x,k)=>basis(1<<k,x)).reduce(plus),r=C.map((row,k)=>basis(1<<k,row[j])).reduce(plus);
 ok(pm(pm(e,l,true),r,true)[15]===-(i===j?e[15]:0n));ok(pm(pm(e,r,true),l,true)[15]===(i===j?e[15]:0n));
 }
}
console.log({reviewerExactChecks:t});

// Exact integer reflection-cone/Gram identities (not a regulator or Pfaffian comparison).
const dot=(u,v)=>u.reduce((s,x,i)=>s+x*v[i],0n);
const det=A=>A.length===0?1n:A[0].reduce((r,x,j)=>r+((j%2)?-1n:1n)*x*det(A.slice(1).map(u=>u.filter((_,k)=>k!==j))),0n);
const choose=(n,k,s=0)=>k===0?[[]]:Array.from({length:n-s},(_,i)=>i+s).flatMap(i=>choose(n,k-1,i+1).map(a=>[i,...a]));
let count=0;const ck=x=>{if(!x)throw Error('check '+count);count++};
for(let seed=0;seed<36;seed++){
let F=Array.from({length:3},(_,u)=>Array.from({length:5},(_,a)=>Array.from({length:3},(_,i)=>BigInt((7*seed+11*u+13*a+17*i+19*u*a+23*u*i+29*a*i)%29-14))));
let W=F.map((_,u)=>[BigInt(u+1),BigInt((u+seed)%4-1)]);
for(let u=0;u<3;u++)for(let v=0;v<3;v++){
let K=F[v][0].map((_,i)=>F[u][0].map((_,j)=>F[u].reduce((s,_,a)=>s+F[v][a][i]*F[u][a][j],0n)));
for(let k=0;k<=3;k++)for(let I of choose(3,k))for(let J of choose(3,k)){
let left=det(I.map(i=>J.map(j=>K[i][j])))*dot(W[v],W[u]);
let right=0n;for(let R of choose(5,k))for(let d=0;d<2;d++)right+=W[v][d]*det(R.map(a=>I.map(i=>F[v][a][i])))*W[u][d]*det(R.map(a=>J.map(j=>F[u][a][j])));
ck(left===right);
}
}
}
if(typeof console!=="undefined")console.log(count+" exact identities");count


const z=(a=0,b=0,c=0,d=0)=>[a,b,c,d],Z=z(),one=z(1);
const a=(x,y)=>x.map((v,k)=>v+y[k]), sc=(x,k)=>x.map(v=>v*k), g=([a,b,c,d])=>[a,b,-c,-d];
const p=([a,b],[c,d])=>[a*c+3*b*d,a*d+b*c], m=(x,y)=>[...a(p(x.slice(0,2),y.slice(0,2)),sc(p(x.slice(2),y.slice(2)),-1)),...a(p(x.slice(0,2),y.slice(2)),p(x.slice(2),y.slice(0,2)))];
const M=(n,k,f)=>Array.from({length:n},(_,i)=>Array.from({length:k},(_,j)=>f(i,j)));
const eye=n=>M(n,n,(i,j)=>i===j?one:Z),mat=x=>x.map(r=>r.map(v=>typeof v==="number"?z(v):v));
const A=(X,Y)=>M(X.length,X[0].length,(i,j)=>a(X[i][j],Y[i][j])), S=(X,k)=>X.map(r=>r.map(v=>sc(v,k))), dag=X=>M(X[0].length,X.length,(i,j)=>g(X[j][i])), prod=(X,Y)=>M(X.length,Y[0].length,(i,j)=>X[i].reduce((v,x,k)=>a(v,m(x,Y[k][j])),Z));
const mul=(...v)=>v.reduce(prod), add=(...v)=>v.reduce(A), scale=(X,x)=>X.map(r=>r.map(v=>m(v,x)));
const kron=(X,Y)=>M(X.length*Y.length,X[0].length*Y[0].length,(p,q)=>m(X[Math.floor(p/Y.length)][Math.floor(q/Y[0].length)],Y[p%Y.length][q%Y[0].length]));
const s1=mat([[0,1],[1,0]]),s2=mat([[0,z(0,0,-1)],[z(0,0,1),0]]),s3=mat([[1,0],[0,-1]]), gamma=[kron(s1,eye(2)),kron(s2,s1),kron(s2,s2),kron(s2,s3)];
const J=mat([[0,1],[-1,0]]),L=S(J,-1), Q=kron(J,gamma[0]), unit4=eye(4),unit8=eye(8),unit16=eye(16),G=mul(gamma[1],gamma[0],gamma[2]);
const Df=kron(S(s1,-1),unit4);
const H=kron(L,add(kron(mat([[1,0],[0,0]]),gamma[1]),kron(mat([[0,0],[0,1]]),gamma[2])));
const B=S(unit16,.5),P=M(16,4,(i,j)=>i<8&&i%4===j?one:Z);
let count=0;
for(const [c,s,h,kcoef] of [[z(0),z(1),z(1),z(-3/8)],[z(0,.5),z(.5),z(2,1),z(-9/16,-1/4)]]){
 const Dn=add(scale(unit8,sc(c,-1)),scale(Q,s));
 const W=M(16,16,(i,j)=>i<8&&j<8?Df[i][j]:i>=8&&j>=8?Dn[i-8][j-8]:Z);
 const Ai=M(16,16,(i,j)=>i>=8&&j>=8?a(unit8[i-8][j-8],m(sc(h,-1),Q[i-8][j-8])):Z);
 const X=add(mul(dag(W),H),mul(dag(H),W)),Y=add(mul(dag(W),B),mul(dag(B),W),mul(dag(H),H));
 const D1=S(add(H,S(mul(W,X),-.5)),.5),D2=S(add(B,S(mul(H,X),-.5),S(mul(W,Y),-.5),S(mul(W,X,X),.375)),.5);
 const Schur=S(mul(dag(P),add(D2,S(mul(D1,Ai,D1),-1)),P),.5);
 for(const [U,V] of [[mul(dag(W),W),unit16],[Schur,scale(G,kcoef)]]){
  for(let i=0;i<U.length;i++)for(let j=0;j<U[0].length;j++)
   if(!U[i][j].every((x,k)=>{count++;return x===V[i][j][k]}))throw Error("exact polar and Schur");
 }
}
console.log(count+" exact Q(sqrt(3),i) unitary and Schur checks");

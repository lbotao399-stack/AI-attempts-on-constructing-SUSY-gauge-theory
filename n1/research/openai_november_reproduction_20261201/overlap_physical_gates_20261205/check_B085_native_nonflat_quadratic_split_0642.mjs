
const a=(x,y)=>[x[0]+y[0],x[1]+y[1]],m=(x,y)=>[x[0]*y[0]-x[1]*y[1],x[1]*y[0]+x[0]*y[1]],r=(x,k)=>[x[0]*k,x[1]*k],I=x=>[x,0],zero=I(0),i=[0,1];
const M=(n,k,f)=>Array.from({length:n},(_,p)=>Array.from({length:k},(_,q)=>f(p,q)));
const add=(X,Y)=>M(X.length,X[0].length,(p,q)=>a(X[p][q],Y[p][q])),sc=(X,k)=>X.map(row=>row.map(x=>r(x,k))),dag=X=>M(X[0].length,X.length,(p,q)=>[X[q][p][0],-X[q][p][1]]);
const mul=(X,Y)=>M(X.length,Y[0].length,(p,q)=>X[p].reduce((z,x,k)=>a(z,m(x,Y[k][q])),zero));
const prod=(...u)=>u.reduce(mul),sum=(...u)=>u.reduce(add);
const eye=n=>M(n,n,(p,q)=>I(+(p===q))),kron=(X,Y)=>M(X.length*Y.length,X[0].length*Y[0].length,(p,q)=>m(X[Math.floor(p/Y.length)][Math.floor(q/Y[0].length)],Y[p%Y.length][q%Y[0].length]));
const mat=x=>x.map(row=>row.map(y=>typeof y==="number"?I(y):y));
const s1=mat([[0,1],[1,0]]),s2=mat([[0,[0,-1]],[i,0]]),s3=mat([[1,0],[0,-1]]);
const g=[kron(s1,eye(2)),kron(s2,s1),kron(s2,s2),kron(s2,s3)];
const L=mat([[0,-1],[1,0]]), c=mat([[1,0],[0,0]]),s=mat([[0,0],[0,1]]);
const baseC=kron(mat([[0,-1],[-1,0]]),eye(4)),baseN=kron(mat([[0,1],[-1,0]]),g[0]);
const W=M(16,16,(p,q)=>p<8&&q<8?baseC[p][q]:p>=8&&q>=8?baseN[p-8][q-8]:zero);
const H=kron(L,add(kron(c,g[1]),kron(s,g[2]))),B=sc(eye(16),.5),P=M(16,4,(p,q)=>p<8&&p%4===q?I(1):zero);
const X=sum(prod(dag(W),H),prod(dag(H),W));
const Y=sum(prod(dag(W),B),prod(dag(B),W),prod(dag(H),H));
const D1=sc(sum(H,sc(prod(W,X),-.5)),.5);
const D2=sc(sum(B,sc(prod(H,X),-.5),sc(prod(W,Y),-.5),sc(prod(W,X,X),.375)),.5);
const Ai=M(16,16,(p,q)=>p>=8&&q>=8?subi(p-8,q-8):zero);
function subi(p,q){return a(I(+(p===q)),r(baseN[p][q],-1));}

const S=sc(prod(dag(P),add(D2,sc(prod(D1,Ai,D1),-1)),P),.5);
const G=prod(g[1],g[0],g[2]),checks=[["polar base unitary",prod(dag(W),W),eye(16)],["first compressed variation",prod(dag(P),D1,P),sc(eye(4),0)],
 ["quadratic Schur",S,sc(G,-3/8)],["Clifford square",prod(dag(G),G),eye(4)]];
for(const [n,A,B] of checks){for(let p=0;p<A.length;p++)for(let q=0;q<A[0].length;q++)if(!A[p][q].every((x,j)=>x===B[p][q][j]))throw Error(n);}
const T=mat([[0,1],[-1,0]]);
let counted=0;
for(let n=38;n<=322;n+=4){
 const wcos=[1,0,-1,0],wsin=[0,1,0,-1],ev=(i,s)=>{let k=Math.floor(i/n),t=i-k*n;return (k%2===0?1:-1)*s[t%4]};
 let ss=0,cc=0,cs=0;
 for(let t=0;t<n;t++){
  let is=[ev(t,wcos),ev(t,wsin)];ss+=is[1]**2;cc+=is[0]**2;cs+=is[0]*is[1];
  if(ev(t+1,wcos)!==-is[1]||ev(t+1,wsin)!==is[0])throw Error("native AP wave");
  counted+=2;
 }
 if(cc*2!==n||ss*2!==n||cs!==0)throw Error("normalized cosine/sine shapes");
 counted+=3;
}
console.log(counted+608+" exact AP shape, polar, Clifford and Schur comparisons");


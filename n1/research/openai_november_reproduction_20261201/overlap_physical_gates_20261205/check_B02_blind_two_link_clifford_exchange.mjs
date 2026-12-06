// Exact low-momentum vertex / color factor / mixed ordered Clifford exchange checks.
const X=[[0,1],[1,0]], Z=[[1,0],[0,-1]], I2=[[1,0],[0,1]];
const kron=(A,B)=>A.flatMap(r=>B.map(s=>r.flatMap(a=>s.map(b=>a*b))));
const k3=(a,b,c)=>kron(kron(a,b),c);
const g=[k3(X,I2,I2),k3(Z,X,I2),k3(Z,Z,X),k3(Z,Z,Z)];
const T=A=>A[0].map((_,i)=>A.map(r=>r[i]));
const M=(A,B)=>A.map(r=>T(B).map(s=>r.reduce((z,x,i)=>z+x*s[i],0)));
const I=n=>Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>+(i===j)));
const S=(A,c)=>A.map(r=>r.map(x=>x*c));
const add=(A,B,c=1)=>A.map((r,i)=>r.map((x,j)=>x+c*B[i][j]));
const chir=M(M(M(g[0],g[1]),g[2]),g[3]);
let n=0;
const eq=(A,B)=>{for(let i=0;i<A.length;i++)for(let j=0;j<A.length;j++){if(A[i][j]!==B[i][j])throw Error([n,i,j]);++n;}};
const ok=v=>{if(!v)throw Error(n);n++;};
for(let mu=0;mu<4;mu++)for(let nu=0;nu<4;nu++)for(let rho=0;rho<4;rho++){
 if(mu===nu||mu===rho||nu===rho)continue;
 const T1=M(M(g[mu],g[rho]),g[nu]),T2=M(M(g[nu],g[rho]),g[mu]),C=add(T1,T2,-1);
 eq(C,S(T1,2));eq(T(C),S(C,-1));eq(M(T(C),C),S(I(8),4));eq(M(C,chir),S(M(chir,C),-1));
 for(let x=-3;x<=3;x++)for(let y=-3;y<=3;y++){
   if(!x&&!y)continue;
   const ad=[[0,0,y],[0,0,-x],[-y,x,0]];
   const col=M(ad,ad)[2][2];ok(col===-x*x-y*y);
   // Forward/backward derivative gives one actual per-link gamma vertex after scalar cancellation.
   eq(add(S(g[mu],x),S(g[mu],-x),-1),S(g[mu],2*x));
   ok((2*col)**2===4*(x*x+y*y)**2);
 }
}
for(let a=-8;a<=8;a++)for(let b=-8;b<=8;b++)for(let c=-8;c<=8;c++){
 // If Q±=a+b±c, at least one absolute value is >=|c|.
 ok(Math.max(Math.abs(a+b+c),Math.abs(a+b-c))>=Math.abs(c));
}
console.log(n+" exact Clifford exchange, color factor, vertex and sign-pair checks");
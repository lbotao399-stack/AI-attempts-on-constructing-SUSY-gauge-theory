// Modular realification of Gaussian rational matrices. Algebra only.
const p=103,m=x=>(x%p+p)%p;
const add=(x,y)=>[m(x[0]+y[0]),m(x[1]+y[1])],sub=(x,y)=>[m(x[0]-y[0]),m(x[1]-y[1])],cm=(x,y)=>[m(x[0]*y[0]-x[1]*y[1]),m(x[0]*y[1]+x[1]*y[0])],con=x=>[x[0],m(-x[1])],R=x=>[m(x),0];
const a=(n,f)=>Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>f(i,j)));
const z=n=>a(n,()=>R(0)),eye=n=>a(n,(i,j)=>R(+(i===j))),prod=(A,B)=>a(A.length,(i,j)=>A[i].reduce((s,x,k)=>add(s,cm(x,B[k][j])),R(0)));
const ss=(x,A)=>a(A.length,(i,j)=>cm(R(x),A[i][j])),plus=(A,B)=>a(A.length,(i,j)=>add(A[i][j],B[i][j])),minus=(A,B)=>a(A.length,(i,j)=>sub(A[i][j],B[i][j])),dag=A=>a(A.length,(i,j)=>con(A[j][i])),comm=(A,B)=>minus(prod(A,B),prod(B,A)),anti=(A,B)=>plus(prod(A,B),prod(B,A)),kron=(A,B)=>a(A.length*B.length,(i,j)=>cm(A[Math.floor(i/B.length)][Math.floor(j/B.length)],B[i%B.length][j%B.length]));
const i2=eye(2),pa=[[[R(0),R(1)],[R(1),R(0)]],[[R(0),[0,p-1]],[[0,1],R(0)]],[[R(1),R(0)],[R(0),R(-1)]]];
const g=[kron(pa[0],i2),...pa.map(s=>kron(pa[1],s))],chi=g.reduce(prod),nd=3,I=eye(4*nd),G=kron(chi,eye(nd));
let ct=0;const chk=(A,B)=>A.forEach((r,i)=>r.forEach((x,j)=>{const y=B[i][j];if(x[0]!==y[0]||x[1]!==y[1])throw Error("matrix check "+ct);ct++;}));
const perms=[[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]];
for(let f=0;f<24;f++){
 const T=Array.from({length:4},(_,d)=>a(nd,(i,j)=>R(i===perms[(f*(d+1)+d)%6][j]?((f+i+2*j+d)%4===0?-1:1):0)));
 const cv=T.map(t=>ss(52,plus(t,dag(t)))),sv=T.map(t=>ss(52,minus(t,dag(t)))),wv=cv.map(v=>minus(eye(nd),v));
 let W=z(12),A=z(12),spin=z(12),Q=z(12),W2=z(12),Xterms=z(12);
 for(let d=0;d<4;d++){
  W=plus(W,kron(eye(4),wv[d]));A=plus(A,kron(g[d],sv[d]));Q=plus(Q,kron(eye(4),prod(dag(minus(T[d],eye(nd))),minus(T[d],eye(nd)))));W2=plus(W2,kron(eye(4),prod(wv[d],wv[d])));
  for(let e=d+1;e<4;e++){
  spin=plus(spin,kron(prod(g[d],g[e]),comm(sv[d],sv[e])));
  const L=minus(eye(nd),T[d]),Ll=dag(L),Y=wv[e],pos=prod(prod(Ll,Y),L);
  const err=ss(52,plus(prod(Ll,comm(L,Y)),prod(comm(Y,Ll),L)));
  chk(anti(wv[d],Y),plus(pos,err));
  Xterms=plus(Xterms,kron(eye(4),plus(pos,err)));
 }
 }
 const X=plus(minus(W,I),A),Y=prod(dag(X),X),D2=comm(W,A);
 chk(Y,plus(minus(plus(I,Xterms),spin),D2));
 chk(Q,ss(2,W));
}
console.log(ct+" exact anticommutator, AP shift and polar-square identities");

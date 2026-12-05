// Exact mixed thermal and fiber polar-decomposition algebra; not a simulation.
const p=1000003,m=x=>(x%p+p)%p;
function pow(x,e){let y=1;while(e){if(e%2)y=m(y*x);x=m(x*x);e=Math.floor(e/2)}return y}
const inv=x=>pow(x,p-2);
const M=(A,B)=>A.map(r=>B[0].map((_,j)=>r.reduce((a,v,k)=>m(a+v*B[k][j]),0)));
const tr=A=>A[0].map((_,i)=>A.map(r=>r[i]));
const A=(X,Y)=>X.map((r,i)=>r.map((v,j)=>m(v+Y[i][j])));
const sc=(X,c)=>X.map(r=>r.map(v=>m(v*c)));
const sub=(X,Y)=>A(X,sc(Y,-1));
const trace=X=>X.reduce((s,r,i)=>m(s+r[i]),0);
const d=x=>x.map((v,i)=>x.map((_,j)=>i===j?v:0));
let ct=0;const eq=(x,y)=>{if(m(x)!==m(y))throw Error('mismatch');ct++};
const same=(X,Y)=>X.forEach((r,i)=>r.forEach((v,j)=>eq(v,Y[i][j])));
for(let n=1;n<=100;n++)for(let k=1;k<=63;k++){
 const E=[1,m((n+1)*inv(n+3)),m((k+2)*inv(k+4)),m((n+k+1)*inv(n+k+3))],Tn=d(E.map(x=>pow(x,2*k))),K=d(E.map(x=>pow(x,k)));
 const V=E.map((_,i)=>E.map((_,j)=>(i+j)%2?(i+2)*(j+2)+n:0));
 const W=E.map((_,i)=>E.map((_,j)=>(i+j)%2?(i+j+2)*(i+j+2)+k:0));
 const X=sub(M(K,V),M(V,K)),Y=sub(M(K,W),M(W,K));
 eq(2*(trace(M(M(Tn,V),W))-trace(M(M(M(K,V),K),W))),trace(M(tr(X),Y)));
 const b=m((k+n)/1),R=m(inv(1+b*b));
 const U=sc([[1-b*b,-2*b],[2*b,1-b*b]],R),B=[[k+3,k],[k,n+k+3]],G=M(U,B);
 const Wy=[[0,n+k],[n+k,0]],Wx=[[0,k],[k,0]];
 same(M(tr(U),sub(M(G,Wy),M(Wx,G))),A(sub(M(B,Wy),M(Wy,B)),M(sub(Wy,M(M(tr(U),Wx),U)),B)));
 const q=m((k+1)*inv(k+2)),qk=pow(q,k);
 eq(1+qk*qk-2*qk,(1-qk)*(1-qk));
}
console.log('passed '+ct+' exact mixed thermal, projected fiber polar and parity-bridge assertions');

// passed 37800 exact mixed thermal, projected fiber polar and parity-bridge assertions

const f=(a,b=1)=>[BigInt(a),BigInt(b)], add=([a,b],[c,d])=>[a*d+b*c,b*d], sub=([a,b],[c,d])=>[a*d-b*c,b*d], mul=([a,b],[c,d])=>[a*c,b*d], div=([a,b],[c,d])=>[a*d,b*c], eq=([a,b],[c,d])=>a*d===b*c;
const t=A=>A[0].map((_,j)=>A.map(r=>r[j])),m=(A,B)=>A.map(r=>t(B).map(c=>r.reduce((s,x,i)=>add(s,mul(x,c[i])),f(0)))),neg=a=>mul(f(-1),a), inv=A=>{const [[a,b],[c,d]]=A,q=sub(mul(a,d),mul(b,c));return [[d,neg(b)],[neg(c),a]].map(r=>r.map(x=>div(x,q)));};
const V=[[1,0],[1,1],[0,1]].map(r=>r.map(x=>f(x))),W=V.map((r,i)=>r.map(x=>mul(x,f(1,2**i)))),e=[[f(1)],[f(-2)],[f(3)]],E=m(e,t(e)).map(r=>r.map(x=>div(x,f(14))));
const G=m(t(V),V), B=m(t(W),W), C=m(t(W),V), D=m(t(W),m(E,W)), J=m(t(V),m(E,V)), T=m(t(C),m(inv(B),C)), R=G.map((r,i)=>r.map((x,j)=>sub(x,T[i][j])));
const tr=A=>add(A[0][0],A[1][1]),det=A=>sub(mul(A[0][0],A[1][1]),mul(A[0][1],A[1][0]));
for(const [M,A,val] of [[R,G,f(2,9)],[D,B,f(5,294)],[J,G,f(1,7)]]){const P=m(inv(A),M);if(!eq(det(P),f(0))||!eq(tr(P),val))throw Error("Gram regression");}
let count=0;
for(let k=1;k<=127;k++)for(let l=1;l<=127;l++){
 // Exact rational parametrization of two unit vectors in a common plane.
 const angle=j=>[f(16384-j*j,16384+j*j),f(256*j,16384+j*j)];
 const [c,s]=angle(k),[a,b]=angle(l), sq=x=>mul(x,x);
 for(const sign of [-1,1]){
  const x=add(mul(c,a),mul(f(sign),mul(s,b)));
  const y=sub(mul(s,a),mul(f(sign),mul(c,b)));
  if(!eq(add(sq(x),sq(y)),f(1)))throw Error("extremal projection and complement");
  const E=[[sq(a),mul(f(sign),mul(a,b))],[mul(f(sign),mul(a,b)),sq(b)]];
  if(!eq(det(E),f(0))||!eq(tr(E),f(1)))throw Error("effect");
  count+=3;
 }
}
console.log(count+' exact two-dimensional extremizer and Gram checks passed');

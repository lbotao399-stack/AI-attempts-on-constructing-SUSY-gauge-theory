import assert from 'node:assert/strict';
const p=65537, mod=x=>((x%p)+p)%p;
const inv=x=>{if(!mod(x))throw Error("singular");let n=p-2,y=1;while(n){if(n&1)y=mod(y*x);x=mod(x*x);n>>=1}return y};
const I=n=>Array.from({length:n},(_,j)=>Array.from({length:n},(_,k)=>+(j===k)));
const add=(A,B,s=1)=>A.map((r,i)=>r.map((v,j)=>mod(v+s*B[i][j])));
const mul=(A,B)=>A.map(r=>B[0].map((_,i)=>mod(r.reduce((s,v,k)=>s+v*B[k][i],0))));
const inverse=A=>{
 const n=A.length,B=A.map((r,i)=>[...r,...I(n)[i]]);
 for(let i=0;i<n;i++){
  let w=B.findIndex((r,j)=>j>=i&&r[i]);if(w<0)throw Error('singular');
  [B[i],B[w]]=[B[w],B[i]];
  const q=inv(B[i][i]);B[i]=B[i].map(x=>mod(q*x));
  for(let j=0;j<n;j++)if(j!==i){const q=B[j][i];B[j]=B[j].map((x,k)=>mod(x-q*B[i][k]));}
 }return B.map(r=>r.slice(n));
};
let counts=0;
const ok=x=>{assert.ok(x);counts++};
const eq=(x,y)=>{assert.deepEqual(x,y);counts++};
const t=A=>A[0].map((v,j)=>A.map(r=>r[j]));
const s=mod(3*inv(5)),c=mod(4*inv(5));
const X=[[1,0,0],[0,c,mod(-s)],[0,s,c]],Y=[[c,0,s],[0,1,0],[mod(-s),0,c]];
eq(mul(X,t(X)),I(3));eq(mul(Y,t(Y)),I(3));ok(JSON.stringify(mul(X,Y))!==JSON.stringify(mul(Y,X)));
for(let i=1;i<125;i++)for(let j=1;j<15;j++){
 const A=[[i,4,2],[4,3*i+5,7],[2,7,9+5*i]],V=add(add(X,t(X)),add(Y,t(Y)),mod(-1));
 const shift=I(3).map(r=>r.map(x=>mod(x*256*j)));
 if(JSON.stringify(mul(A,V))===JSON.stringify(mul(V,A)))continue;
 let R,W;
 try{R=inverse(add(A,shift,-1));W=inverse(add(add(A,V),shift,-1));}catch(e){continue;}
 const L=inverse(add(I(3),mul(R,V))), K=inverse(add(I(3),mul(V,R)));
 eq(mul(W,W),mul(mul(L,mul(R,R)),K));
 eq(W,mul(L,R));eq(W,mul(R,K));
}
for(let N=2;N<90;N++)for(let a=1;a<=N;a++){
 let n=0;for(let k=0;k<N;k++){const q=Math.min(k,N-k);if(q<=a)n++}
 ok(n<=Math.min(N,2*a+1));ok(n**3<=27*a**3);
}
for(let r=1;r<30;r++)for(let l=-90;l<91;l++)if(Math.abs(l)<=r)ok(4*r**4>=(l*l+r*r)**2);
console.log(counts+' exact or modular checks');

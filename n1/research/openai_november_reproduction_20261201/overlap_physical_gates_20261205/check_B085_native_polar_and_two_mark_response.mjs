// Exact Jacobi polar-capture and two-distinct-block Pfaffian algebra fixtures.
const I=n=>Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>i===j?1n:0n));
const det=A=>A.length===0?1n:A[0].reduce((s,v,j)=>s+(j%2?-v:v)*det(A.slice(1).map(r=>r.filter((_,i)=>i!==j))),0n);
const T=A=>A[0].map((_,i)=>A.map(r=>r[i]));
const mat=(n,fn)=>Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>fn(i,j)));
function ok(v,e){if(!v)throw Error(e);}
let pol=0,cf=0;
for(let a=-2;a<=2;a++)for(let b=-2;b<=2;b++)for(let c=-2;c<=2;c++)for(let d=-2;d<=2;d++){
 const Z=[[BigInt(a),BigInt(b)],[BigInt(c),BigInt(d)]],R=4n;
 const M=mat(4,(i,j)=>i===j?R:i<2&&j>=2?Z[i][j-2]:j<2&&i>=2?-Z[j][i-2]:0n);
 const V=mat(2,(i,j)=>(i===j?R*R:0n)+Z[0][i]*Z[0][j]+Z[1][i]*Z[1][j]);
 ok(det(M)===det(V),"coarse signed polar determinant");
 for(const u of [1n,2n])for(const v of [1n,3n]){
   const U=[[u,0n],[0n,v],[0n,0n],[0n,0n]],N=M.map((r,i)=>r.slice()).map((r,i)=>r.map((m,j)=>i===j&&i<2?m+1n:m));
   const B=N.map((r,i)=>r.concat(U[i])).concat(T(U).map(r=>r.map(x=>-x).concat([0n,0n])));
   ok(det(B)===u*u*v*v*det(N.slice(2).map(r=>r.slice(2))),"Jacobi actual capture minor");
   pol++;
 }
}
const zero=()=>[0n,0n,0n,0n],mul=(a,b)=>[a[0]*b[0],a[0]*b[1]+a[1]*b[0],a[0]*b[2]+a[2]*b[0],a[0]*b[3]+a[1]*b[2]+a[2]*b[1]+a[3]*b[0]];
function pf(A,ind){
 if(!ind.length)return [1n,0n,0n,0n];
 const out=zero();for(let j=1;j<ind.length;j++){const e=mul(A[ind[0]][ind[j]],pf(A,ind.slice(1).filter((_,k)=>k!==j-1)));for(let k=0;k<4;k++)out[k]+=(j%2?1n:-1n)*e[k];}
 return out;
}
let rng=2372641;const z=()=>{rng=(Math.imul(rng,1664525)+1013904223)>>>0;return BigInt((rng%7)-3);};
for(let n of [4,6,8,10])for(let w=0;w<300;w++){
 const d=Array.from({length:n/2},()=>{const a=z();return a<0n?-a:a;});const A=mat(n,()=>zero());const all=Array.from({length:n},(_,i)=>i);
 for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){const a=[i%2===0&&j===i+1?d[i/2]:0n,z(),z(),0n];A[i][j]=a;A[j][i]=a.map(x=>-x);}
 let t=0n;for(let i=0;i<d.length;i++)for(let j=i+1;j<d.length;j++){
   const ind=[2*i,2*i+1,2*j,2*j+1];const s=d.reduce((p,v,k)=>i===k||j===k?p:p*v,1n);
   t+=s*pf(A,ind)[3];
 }
 ok(t===pf(A,all)[3],"distinct base pairs mixed Pf polynomial");cf++;
}
console.log("exact polar and paired-mark fixtures",pol,cf);

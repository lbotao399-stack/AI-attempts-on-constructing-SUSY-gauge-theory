console.log(`${(() => {
let count=0;function ok(x){if(!x)throw Error("test "+count);count++}
function pf(A){
 if(!A.length)return [1n];
 const z=Array(A.length/2+1).fill(0n);
 for(let j=1;j<A.length;j++){
  const E=A.map((_,i)=>i).filter(i=>i!==0&&i!==j), s=j%2?1n:-1n, w=pf(E.map(i=>E.map(k=>A[i][k])));
  w.forEach((v,k)=>{z[k]+=s*v*A[0][j][0];z[k+1]+=s*v*A[0][j][1]});
 }
 return z;
}
const p=65537,m=x=>((x%p)+p)%p;
const mat=(n,k,f)=>Array.from({length:n},(_,i)=>Array.from({length:k},(_,j)=>m(f(i,j))));
const I=n=>mat(n,n,(i,j)=>+(i===j)),add=(A,B,s=1)=>mat(A.length,A[0].length,(i,j)=>A[i][j]+s*B[i][j]),sc=(A,s)=>mat(A.length,A[0].length,(i,j)=>s*A[i][j]);
const tr=A=>mat(A[0].length,A.length,(i,j)=>A[j][i]),mul=(A,B)=>mat(A.length,B[0].length,(i,j)=>A[i].reduce((a,x,k)=>a+x*B[k][j],0));
const trace=A=>m(A.reduce((s,r,i)=>s+r[i],0)),eq=(A,B)=>A.every((r,i)=>r.every((x,j)=>x===B[i][j]));
function pow(a,n){let x=1;for(;n;n>>=1){if(n&1)x=m(x*a);a=m(a*a);}return x;}
const inv=x=>pow(m(x),p-2);
function mi(A){const n=A.length,B=A.map((r,i)=>r.concat(I(n)[i]));for(let i=0;i<n;i++){
 let j=i;while(j<n&&!B[j][i])j++;if(j===n)return null;[B[i],B[j]]=[B[j],B[i]];
 const r=inv(B[i][i]);for(let k=i;k<2*n;k++)B[i][k]=m(B[i][k]*r);
 for(let j=0;j<n;j++)if(i!==j){const r=B[j][i];for(let k=i;k<2*n;k++)B[j][k]=m(B[j][k]-r*B[i][k]);}
 }return B.map(r=>r.slice(n));}
for(let mode=0;mode<2;mode++)for(let u=1n;u<=31n;u++)for(let a=1n;a<=11n;a++){
 const d=mode?6:4, den=25n*19n*(1n+u*u), t=Number(a)*inv(19)%p;
 // first plus pair and following minus pair have exact GW rotations; last optional plus pair is an index kernel.
 const DD=Array.from({length:d},(_,i)=>Array.from({length:d},(_,j)=>i===j&&i<4?25n*19n:i===0&&j===2?-25n*19n*u:i===2&&j===0?25n*19n*u:i===1&&j===3?25n*19n*u:i===3&&j===1?-25n*19n*u:0n));
 const vv=mode?[[3n,0n,0n,0n,4n,0n],[0n,3n,0n,0n,0n,4n]]:[[5n,0n,0n,0n],[0n,5n,0n,0n]];
 const PP=DD.map((r,i)=>r.map((_,j)=>vv[0][i]*vv[0][j]+vv[1][i]*vv[1][j]));
 const FF=DD.map((r,i)=>r.map((z,j)=>z+a*(1n+u*u)*PP[i][j]));
 const FFp=DD.map((r,i)=>r.map((z,j)=>(i===j?den:0n)-z));
 const sk=FF.map((r,i)=>r.map((_,j)=>{const s=i%2?-1n:1n;return [s*FF[i^1][j],s*FFp[i^1][j]];}));
 const c=pf(sk);ok(c.every(x=>x>=0n));ok(c[0]>0n);
 const Pd=PP.map(row=>row.map(x=>m(Number(x)*inv(25))));
 const F=FF.map(row=>row.map(x=>m(Number(x)*inv(Number(den)))));
 const Y=mi(F);if(!Y)continue;
 const rey=sc(add(Y,tr(Y)),inv(2)), C=add(add(rey,I(d),-1),sc(Pd,m(t*inv(1+t))));
 const W=add(mul(Pd,Y),sc(Pd,-inv(1+t)));
 ok(eq(C,sc(mul(tr(W),W),m(t*(1+t)))));
 const R=sc(mul(Pd,Y),t);
 const md=add(sc(R,1+t),sc(Pd,-t));
 ok(m(trace(C)+inv(1+t)*trace(md))===m(2*Number(c[1]%BigInt(p))*inv(Number(c[0]%BigInt(p)))));
 }
return count;
})()} exact identities`);

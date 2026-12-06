// Exact algebraic replay for genuine thermal retained-fiber suppliers; not the AP continuum coefficient.
const P=1009, mod=x=>((x%P)+P)%P,N=6;
const pw=(a,n)=>n?mod((n%2?a:1)*pw(mod(a*a),n>>1)):1;
const inv=a=>{a=mod(a);if(!a)throw Error('zero');return pw(a,P-2);};
const arr=(n,m,f)=>Array.from({length:n},(_,i)=>Array.from({length:m},(_,j)=>mod(f(i,j))));
const id=n=>arr(n,n,(i,j)=>+(i===j)), T=A=>arr(A[0].length,A.length,(i,j)=>A[j][i]);
const add=(A,B)=>arr(A.length,A[0].length,(i,j)=>A[i][j]+B[i][j]);
const sub=(A,B)=>arr(A.length,A[0].length,(i,j)=>A[i][j]-B[i][j]);
const scale=(n,A)=>arr(A.length,A[0].length,(i,j)=>n*A[i][j]);
const mul=(A,B)=>arr(A.length,B[0].length,(i,j)=>A[i].reduce((s,x,k)=>s+x*B[k][j],0));
function elim(A, inverse){const m=A.length,M=A.map((r,i)=>inverse?[...r,...id(m)[i]]:[...r]);let d=1;
 for(let i=0;i<m;i++){let h=i;while(h<m&&!M[h][i])h++;if(h===m)return inverse?null:0;
 if(h!==i){[M[h],M[i]]=[M[i],M[h]];d=-d;}let a=M[i][i],q=inv(a);d=mod(a*d);M[i]=M[i].map(x=>mod(q*x));
 for(let j=0;j<m;j++)if(j!==i){const b=M[j][i];M[j]=M[j].map((x,k)=>mod(x-b*M[i][k]));}}
 return inverse?M.map(r=>r.slice(m)):mod(d);}
function pf(A){if(!A.length)return 1;let z=0;for(let j=1;j<A.length;j++){
 const t=A.map((_,i)=>i).filter(i=>i&&i!==j);z=mod(z+(j%2?1:-1)*A[0][j]*pf(t.map(i=>t.map(k=>A[i][k]))));}return z;}
let n=0;const ok=b=>{if(!b)throw Error('replay failed');n++;};
const eq=(A,B)=>A.forEach((r,i)=>r.forEach((a,j)=>ok(a===B[i][j])));
for(let f=1;f<=48;f++){
 const A=arr(N,N,(i,j)=>i%2===0&&j===i+1?f+i+1:j%2===0&&i===j+1?-(f+j+1):0);
 const X=arr(N,1,(i,j)=>i===0?f:i===2?1:0),Y=arr(N,1,(i,j)=>i===3?f:i===1?-((f+3)*inv(f+1)):0);
 // Ensure X^T A Y=0 by constructing y_3 to cancel x_0 a_01 y_1.
 Y[3][0]=mod(-f*(f+1)*Y[1][0]*inv(f+3));
 const u=mul(A,X),v=mul(A,Y),sigma=sub(mul(u,T(v)),mul(v,T(u))), Ai=elim(A,true);
 eq(mul(mul(sigma,Ai),sigma),arr(N,N,()=>0));
 const S=arr(4,N,(i,j)=>i===j?1+f:i+2===j?1:0), Z=arr(4,4,(i,j)=>((f+1)*(i+1)*(j+3))%31),
 K=sub(Z,T(Z)),Delta=mul(mul(T(S),K),S),B=add(A,Delta);
 const coeff=mod(pf(add(B,sigma))-pf(B));
 for(const z of [0,1,2,17,121,999]){
  const Az=add(A,scale(z,sigma)),Azi=sub(Ai,scale(z,mul(mul(Ai,sigma),Ai)));
  eq(mul(Az,Azi),id(N));ok(pf(Az)===pf(A));
  const left=pf(add(B,scale(z,sigma)));
  ok(left===mod(pf(B)+z*coeff));
  const ratio=mod(left*inv(pf(A)));
  ok(mod(ratio*ratio)===elim(add(id(4),mul(K,mul(mul(S,Azi),T(S)))),false));
 }
 const H0=arr(3,3,(i,j)=>i===j?2+i+f:i+j+1),
 vv=[0,1,2].map(k=>arr(3,3,(i,j)=>i===k&&j===k?f+k:0)),
 B0=sub(scale(f+41,id(3)),H0),R0=elim(B0,true),
 R=elim(vv.reduce(sub,B0),true),Ri=vv.map(V=>elim(sub(B0,V),true));
 if(R0&&R&&Ri.every(Boolean)){
  const L=Ri.reduce((x,r)=>sub(x,sub(r,R0)),sub(R,R0));
  let D=arr(3,3,()=>0);for(let i=0;i<3;i++)for(let j=0;j<3;j++)if(i!==j)D=add(D,mul(mul(mul(mul(R,vv[j]),Ri[i]),vv[i]),R0));
  eq(L,D);
 }
}
for(let i=0;i<3;i++){
 const Pi=arr(3,3,(u,v)=>+(u===v&&u!==i)), A=arr(3,1,(u,v)=>+(u===i));
 eq(mul(Pi,A),arr(3,1,()=>0));
}

for(let f=1;f<=64;f++){
 const D=arr(6,6,(i,j)=>Math.floor(i/2)===Math.floor(j/2)? +(i===j)*(f+5)+i+2*j+1:0);
 const E=arr(6,6,(i,j)=>Math.floor(i/2)!==Math.floor(j/2)?(i+1)*(j+3)+f:0);
 const L=elim(D,true);
 if(L){
    const U=mul(L,E);
    ok(U.reduce((z,r,i)=>mod(z+r[i]),0)===0);
    let deriv=0;
    for(let j=0;j<6;j++)deriv=mod(deriv+elim(arr(6,6,(i,k)=>k===j?E[i][k]:D[i][k]),false));
    ok(deriv===0);
 }
 const A=arr(3,3,(i,j)=>f*(i+2)+2*j+7*i*j);
 let avg=arr(3,3,()=>0),G=0;
 for(const a of [0,1,2])for(const b of [0,1,2].filter(x=>x!==a)){
  const c=3-a-b;
  const parity=((a>b)+(a>c)+(b>c))%2?-1:1;
  for(const x of [1,-1])for(const y of [1,-1]){
    const g=arr(3,3,(i,j)=>i===[a,b,c][j]?[x,y,parity*x*y][j]:0);
    ok(elim(g,false)===1);avg=add(avg,mul(mul(g,A),T(g)));G++;
  }
 }
 const tr=A.reduce((z,r,i)=>mod(z+r[i]),0);
 eq(scale(inv(G),avg),scale(mod(inv(3)*tr),id(3)));
}
console.log(n+' exact skew Pfaffian, pinned two-source and three-resolvent checks passed.');

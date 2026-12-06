// Exact replay of the native equal-plane operator identity and source transfer.
let checks=0;
for(const [p,I] of [[1009,540],[1013,45],[1021,374]]){
 const z=x=>((x%p)+p)%p;
 function pow(a,n){let out=1;for(;n;n>>=1,a=z(a*a))if(n&1)out=z(out*a);return out}
 const inv=a=>pow(z(a),p-2);
 // Derive the actual modular square root of -1; no input-phase convention needed.
 const i=Array.from({length:p},(_,j)=>j).find(j=>z(j*j)===p-1);
 if(i===undefined)throw Error("no Gaussian unit");
 const n=4;
 const m=f=>Array.from({length:n},(_,a)=>Array.from({length:n},(_,b)=>z(f(a,b))));
 const diag=v=>m((a,b)=>a===b?v[a]:0);
 const trans=A=>m((a,b)=>A[b][a]);
 const add=(A,B)=>m((a,b)=>A[a][b]+B[a][b]);
 const scale=(A,c)=>m((a,b)=>c*A[a][b]);
 const neg=A=>scale(A,-1), sub=(A,B)=>add(A,neg(B));
 const mult=(A,B)=>m((a,b)=>A[a].reduce((v,x,c)=>v+x*B[c][b],0));
 const chain=(...S)=>S.reduce(mult);
 const comm=(A,B)=>sub(mult(A,B),mult(B,A));
 const tr=A=>z(A.reduce((v,row,a)=>v+row[a],0));
 const equal=(A,B,k)=>{for(let a=0;a<n;a++)for(let b=0;b<n;b++){if(A[a][b]!==B[a][b])throw Error(k);checks++}};
 const eq=(a,b,k)=>{if(a!==b)throw Error(k);checks++};
 const E=diag([1,1,1,1]);
 const tensor=(A,B)=>m((a,b)=>A[a>>1][b>>1]*B[a&1][b&1]);
 const s1=[[0,1],[1,0]],s2=[[0,z(-i)],[i,0]],s3=[[1,0],[0,z(-1)]],id=[[1,0],[0,1]];
 const gam=[tensor(s1,id),tensor(s2,id),tensor(s3,s1),tensor(s3,s2)];
 for(let a=0;a<4;a++)for(let b=a+1;b<4;b++){
   const gamma=scale(mult(gam[a],gam[b]),i);
   equal(mult(gamma,gamma),E,"Hermitian blade has positive square");
 }
 for(let k=1;k<=96;k++){
  const ts=2+k%15;
  const u=Array.from({length:n},(_,a)=>1+z(31*k+17*(a+1)*(a+1))%67);
  const g=Array.from({length:n},(_,a)=>1+z(13*k+19*(a+2)*(a+2))%71);
  const V=diag(u),R=mult(V,V), G=diag(g), Gi=diag(g.map(inv));
  const W=scale(chain(R,G),ts), F=scale(chain(R,G,G),ts*ts);
  equal(mult(W,G),scale(F,inv(ts)),"matching f");
  equal(mult(W,Gi),scale(R,ts),"matching resolvent");
  const B=m((a,b)=>5+7*(a+b)*k+9*a*b*(1+k)+(a-b)*(a-b)*k*k);
  const H=m((a,b)=>1+9*(a+b+1)*k+5*a*b*(1+k)+(a-b)*(a-b)*(k+2));
  const Y=m((a,b)=>3+(a+2)*(b+1)*(k+2)+7*(a+1)*(a+1)*k*k);
  const Q=mult(Y,trans(Y));
  const Z=chain(H,R,B), Zh=scale(add(Z,trans(Z)),inv(2)), Za=scale(sub(Z,trans(Z)),inv(2));
  const L=add(chain(F,Z,R),chain(R,trans(Z),F));
  const sc=chain(W,Gi), herm=comm(G,comm(G,Zh)),skew=comm(mult(G,G),Za);
  equal(L,add(scale(chain(W,Zh,W),2),chain(sc,add(herm,skew),sc)),"quadratic and skew");
  const RQ=chain(sc,Q,sc);
  eq(tr(mult(RQ,herm)),tr(mult(comm(G,comm(G,RQ)),Zh)),"double transfer sign");
  eq(tr(mult(RQ,skew)),z(-tr(mult(comm(mult(G,G),RQ),Za))),"single transfer sign");
  const Z2=chain(B,R,B);
  const sqrtWproof=chain(V,B,W,Y);
  eq(tr(chain(Q,W,Z2,W)),tr(mult(sqrtWproof,trans(sqrtWproof))),"native positive contraction");
  const commQ0=diag([11,13,17,19]);
  eq(tr(chain(commQ0,add(chain(F,Z2,R),chain(R,Z2,F)))),
     z(2*tr(chain(commQ0,W,Z2,W))),"zero coherence defect for commuting reader");
 }
}
console.log(`${checks} exact equal-plane Clifford, source-square and ordered coherence checks passed.`);

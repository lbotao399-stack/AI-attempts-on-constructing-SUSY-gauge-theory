// Exact modular replay of both AP seam and supported Wilson bond Woodbury; reduced spatial fixture only.
let checks=0, skips=0;
for(const p of [1009,1013,1021]){
 const m=x=>((x%p)+p)%p;
 const ii=Array.from({length:p},(_,j)=>j).find(j=>m(j*j)===p-1);
 const inv=x=>{if(!m(x))throw Error('zero divisor');let n=p-2,z=1;for(x=m(x);n;n>>=1,x=m(x*x))if(n&1)z=m(z*x);return z;};
 const I=d=>Array.from({length:d},(_,i)=>Array.from({length:d},(_,j)=>+(i===j)));
 const zeros=(d,e=d)=>Array.from({length:d},()=>new Array(e).fill(0));
 const add=(A,B)=>A.map((r,i)=>r.map((a,j)=>m(a+B[i][j]))), sc=(f,A)=>A.map(r=>r.map(a=>m(f*a)));
 const sub=(A,B)=>add(A,sc(-1,B));
 const prod=(A,B)=>A.map(r=>B[0].map((_,j)=>m(r.reduce((s,a,k)=>s+a*B[k][j],0))));
 const same=(A,B,str)=>{for(let i=0;i<A.length;i++)for(let j=0;j<A[0].length;j++){checks++;if(m(A[i][j])!==m(B[i][j]))throw Error(str+" "+i+","+j+" prime "+p);}};
 function inverse(A){
  const n=A.length,X=A.map((r,i)=>r.concat(I(n)[i]));
  for(let i=0;i<n;i++){let j=i;while(j<n&&!X[j][i])j++;if(j===n)return null;
   [X[i],X[j]]=[X[j],X[i]];const u=inv(X[i][i]);X[i]=X[i].map(a=>m(u*a));
   for(let k=0;k<n;k++)if(k!==i){const x=X[k][i];X[k]=X[k].map((a,l)=>m(a-x*X[i][l]));}
  }return X.map(r=>r.slice(n));
 }

 const block=(A,r,c)=>r.map(i=>c.map(j=>A[i][j]));
 const transpose=A=>A[0].map((_,j)=>A.map(r=>r[j]));
 function pf(A){
  if(!A.length)return 1;
  const rest=Array.from({length:A.length-1},(_,j)=>j+1);
  return m(rest.reduce((v,j)=>{const rr=rest.filter(k=>k!==j);return v+(j%2?1:-1)*A[0][j]*pf(block(A,rr,rr));},0));
 }
 for(let seed=1;seed<=16;seed++){
  const n=8,rs=[0,1,4,5],es=[2,3,6,7];
  let x0=(0x12345678+0x00fff123*seed)>>>0; const rand=()=>{x0=(Math.imul(1664525,x0)+1013904223)>>>0;return (x0>>>10)%p;}; const native=Array.from({length:n},()=>Array.from({length:n},rand));
  const D=Array.from({length:n},(_,i)=>native[i].map((v,j)=>i===j?0:m(v-native[j][i])));
  const E0=block(D,es,es),R0=block(D,rs,rs),X=block(D,rs,es),Y=block(D,es,rs);
  const invE=inverse(E0),invD=inverse(D);
  if(!invE||!invD){skips++;continue;}
  const S=sub(R0,prod(prod(X,invE),Y)),Si=inverse(S);
  if(!Si)throw Error("wrong exact Schur inversion");
  same(Si,block(invD,rs,rs),"retained inverse equals native projected inverse");
  // Retain full pairs (real skew Majorana site/spin form).
  const t=m(9+seed),V=zeros(4);
  V[0][1]=t;V[1][0]=m(-t);V[2][3]=m(2*t);V[3][2]=m(-2*t);
  const P=block(I(n),rs,Array.from({length:n},(_,j)=>j));
  const delta=prod(prod(transpose(P),V),P),K=add(D,delta);
  same(sub(block(K,rs,rs),prod(prod(X,invE),Y)),add(S,V),"uniquely lifted retained diagonal-block correction");
  const Ki=inverse(K),Ninv=inverse(add(S,V));
  if(!Ki||!Ninv){skips++;continue;}
  same(Ninv,block(Ki,rs,rs),"corrected retained physical inverse");
  const jj=Array.from({length:n},(_,i)=>[m(1+i*i+seed)]),ll=Array.from({length:n},(_,i)=>[m(3*i+seed*i*i+4)]);
  const jr=block(jj,rs,[0]),je=block(jj,es,[0]),lr=transpose(block(ll,rs,[0])),le=transpose(block(ll,es,[0]));
  const jri=sub(jr,prod(prod(X,invE),je)), lri=sub(lr,prod(prod(le,invE),Y));
  const result=add(prod(prod(lri,Ninv),jri),prod(prod(le,invE),je));
  same(result,prod(prod(transpose(ll),Ki),jj),"transported left and right marks plus exact complement contact");
  // Permutation (0,1,4,5,2,3,6,7) is even.
  same([[pf(K)]],[[m(pf(E0)*pf(add(S,V)))]],"full original skew Pfaffian after exact retained retune");
  same([[pf(D)]],[[m(pf(E0)*pf(S))]],"full original skew Pfaffian before retune");
  const W=I(n),Wi=I(n);for(let i=0;i<n;i++){const f=1+Math.floor(i/2);W[i][i]=f;Wi[i][i]=inv(f);}
  same(prod(prod(W,delta),Wi),delta,"canonical time-diagonal correction unchanged by physical norm weight");
  const LG=prod(prod(W,invD),Wi),Mw=inverse(add(I(n),prod(LG,delta)));
  if(!Mw)throw Error("relative inverse failed with genuine full invertibility");
  same(prod(Mw,LG),prod(prod(W,Ki),Wi),"exact physical weighted retuned source identity");
 }
}
const ck=x=>{if(!x)throw Error('rational bound');checks++;};
ck(9n*48n*10000n*102n<10000000n*47n);
ck(4n*1000n+1n===4001n);
ck(2n*9n+40010n<10000n*9n);
console.log(checks+' exact source-contact, Pfaffian, weighted Schur and rational norm assertions passed; '+skips+' modular singular fixtures skipped.');

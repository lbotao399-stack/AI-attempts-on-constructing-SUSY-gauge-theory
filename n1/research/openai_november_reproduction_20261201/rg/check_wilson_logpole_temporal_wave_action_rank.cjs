// V8 or Node; exact finite-field coefficient and transfer-wave checks.
function run(){
 const p=1009,M=x=>(x%p+p)%p,X=(a,b)=>M(a*b);
 const rec=x=>{for(let i=1;i<p;i++)if(X(x,i)===1)return i;throw Error("zero inverse");};
 const d=(x,y=0)=>[M(x),M(y)],a=(x,y)=>d(x[0]+y[0],x[1]+y[1]),n=x=>d(-x[0],-x[1]),s=(x,y)=>a(x,n(y));
 const m=(x,y)=>d(X(x[0],y[0]),X(x[0],y[1])+X(x[1],y[0]));
 const inv=x=>{const r=rec(x[0]);return d(r,-X(X(r,r),x[1]));};const div=(x,y)=>m(x,inv(y));
 const res=(A,B,f)=>A.map((r,i)=>r.map((x,j)=>f(x,B[i][j])));
 const mat=(h,w,f)=>Array.from({length:h},(_,i)=>Array.from({length:w},(_,j)=>f(i,j)));
 const I=n=>mat(n,n,(i,j)=>d(i===j?1:0)), O=n=>mat(n,n,()=>d(0));
 const tr=A=>A[0].map((_,j)=>A.map(r=>r[j]));
 const neg=A=>A.map(row=>row.map(n)),sc=(A,b)=>A.map(row=>row.map(x=>m(x,b)));
 const mul=(A,B)=>mat(A.length,B[0].length,(i,j)=>A[i].reduce((t,x,k)=>a(t,m(x,B[k][j])),d(0)));
 const bl=(A,B,C,D)=>[...A.map((r,i)=>[...r,...B[i]]),...C.map((r,i)=>[...r,...D[i]])];
 const eq=(A,B)=>A.every((r,i)=>r.every((x,j)=>x[0]===B[i][j][0]&&x[1]===B[i][j][1]));
 const inv2=A=>{const z=inv(s(m(A[0][0],A[1][1]),m(A[0][1],A[1][0])));return sc([[A[1][1],n(A[0][1])],[n(A[1][0]),A[0][0]]],z);};
 let transfer=0,ap=0;
 for(let f=1;f<=250;f++)for(const z of [1,2,3,17]){
   const Z=d(z,1),R=[[d(f),d(2-f)],[d(2-f),d(f+3)]],K=[[d(1-f),d(f+5)],[d(f-2),d(3-2*f)]];
   const C=sc(K,inv(Z)),B=res(I(2),sc(R,inv(Z)),a);
   if(!s(m(B[0][0],B[1][1]),m(B[0][1],B[1][0]))[0])continue;
   const Q=inv2(B),U=mul(Q,C),V=mul(tr(C),Q),W=res(B,mul(V,C),a);
   const MM=bl(Q,neg(U),neg(V),W),L=bl(B,O(2),tr(C),I(2)),H=bl(neg(R),neg(K),neg(tr(K)),R);
   check(eq(mul(L,res(MM,I(4),s)),sc(H,inv(Z))),"exact transfer-wave identity and derivative");transfer+=32;
 }
 for(const N of [6,12,18,24,36])for(let mu=-35;mu<=35;mu++)for(const z of [1,2,3]){
   const pow=(a,r)=>{let v=d(1);for(;r;r>>=1){if(r&1)v=m(v,a);a=m(a,a);}return v;};
   const A=d(1+X(X(mu,rec(z)),rec(N)));if(!A[0]||!a(d(1),pow(A,N))[0])continue;
   const evalF=(mu,z,r)=>{const ax=a(d(1),div(mu,m(d(N),z)));return div(pow(ax,N-r-1),m(z,a(d(1),pow(ax,N))));};
   const r1=N/3,r2=2*N/3;
   const fa=evalF(d(mu,1),d(z),r1),fb=evalF(d(mu,1),d(z),r2);
   const ga=evalF(d(mu),d(z,1),r1),gb=evalF(d(mu),d(z,1),r2);
   const det=M(X(fa[1],gb[1])-X(fb[1],ga[1]));
   const expected=M(-X(X(fa[0],fb[0]), X(rec(z*z), X(r2-r1,X(rec(N),rec(A[0]))))));
   check(det===expected,"actual wave/mass determinant");ap++;
 }
 return {transfer,ap,total:transfer+ap};
 function check(b,m){if(!b)throw Error(m);}
}
if(typeof console!=="undefined")console.log(run());

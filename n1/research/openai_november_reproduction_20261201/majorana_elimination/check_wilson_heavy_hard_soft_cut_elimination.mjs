const P=1009n, mod=x=>(x%P+P)%P;
const neg=x=>mod(-x);
const inv=x=> {x=mod(x);if(!x)throw Error("singular");let y=1n;for(let n=P-2n;n;n>>=1n,x=mod(x*x))if(n&1n)y=mod(y*x);return y;};
let state=1234;const rnd=()=>BigInt(((state=(Math.imul(state,1664525)+1013904223)>>>0)>>>9)%31)-15n;
const mat=(n,m,f)=>Array.from({length:n},(_,i)=>Array.from({length:m},(_,j)=>mod(f(i,j))));
const rows=n=>Array.from({length:n},(_,i)=>i);
const cut=(A,I,J)=>I.map(i=>J.map(j=>A[i][j]));
const T=A=>mat(A[0].length,A.length,(i,j)=>A[j][i]);
const mul=(A,B)=>mat(A.length,B[0].length,(i,j)=>A[i].reduce((s,x,k)=>s+x*B[k][j],0n));
const add=(A,B)=>mat(A.length,A[0].length,(i,j)=>A[i][j]+B[i][j]);
const eq=(A,B)=>A.every((r,i)=>r.every((x,j)=>x===B[i][j]));
const join=(A,B,C,D)=>[...A.map((r,i)=>[...r,...B[i]]),...C.map((r,i)=>[...r,...D[i]])];
const nT=A=>T(A).map(r=>r.map(neg));
const pf=A=>{if(!A.length)return 1n;let s=0n;for(let j=1;j<A.length;j++){const ids=rows(A.length).filter(i=>i>0&&i!==j);s+=(j%2?1n:-1n)*A[0][j]*pf(cut(A,ids,ids));}return mod(s);};
function iMat(A){A=A.map((r,i)=>[...r,...rows(A.length).map(j=>i===j?1n:0n)]);const n=A.length;for(let i=0;i<n;i++){let j=i;while(j<n&&!A[j][i])j++;if(j===n)return null;[A[i],A[j]]=[A[j],A[i]];const a=inv(A[i][i]);A[i]=A[i].map(x=>mod(x*a));for(j=0;j<n;j++)if(j!==i){const b=A[j][i];A[j]=A[j].map((x,k)=>mod(x-b*A[i][k]));}}return A.map(r=>r.slice(n));}
const skew=n=>{let B=mat(n,n,(i,j)=>i<j?rnd():0n);return mat(n,n,(i,j)=>B[i][j]-B[j][i]);};
let checks=0;
for(let it=0;it<512;it++){
 const a=2,b=2,s=1+(it%2),v=1+(it%2),J=[[0n,1n],[P-1n,0n]],G=mat(a,b,rnd),U=mat(a,v,rnd),V=mat(s,b,rnd),Q=mat(s,v,rnd),A=skew(s),D=skew(v);
 const H=join(J,G,nT(G),J), F=join(mat(a,s,()=>0n),U,nT(V),mat(b,v,()=>0n)), L=join(A,Q,nT(Q),D);
 const Hinv=iMat(H);if(!Hinv)continue;
 const invJ=nT(T(J)); // -J
 const Dhat=add(J,mul(T(G),mul(invJ,G))); 
 if(pf(H)!==pf(Dhat)) throw Error("hard pf"); checks++;
 const eff=add(L,mul(T(F),mul(Hinv,F)));
 if(pf(join(H,F,nT(F),L))!==mod(pf(H)*pf(eff)))throw Error("full pf");checks++;
 const S=rows(s),W=rows(v).map(i=>i+s), AH=[0,1],DH=[2,3];
 const target=add(Q,mul(V.map(r=>r.map(neg)),mul(cut(Hinv,DH,AH),U)));
 if(!eq(cut(eff,S,W),target))throw Error("cross schur");checks++;
 const flipped=join(J,G.map(r=>r.map(neg)),T(G),J), f2=iMat(flipped);
 const eff2=add(L,mul(T(F),mul(f2,F)));
 const q1=cut(eff,S,W),q2=cut(eff2,S,W);
 if(!eq(add(q1,q2),Q.map(r=>r.map(x=>mod(2n*x)))))throw Error("odd cross correction");
 if(!eq(cut(eff,S,S),cut(eff2,S,S))||!eq(cut(eff,W,W),cut(eff2,W,W)))throw Error("even diagonal");
 checks+=2;
}
console.log(checks+" exact hard/soft Pfaffian and bridge parity checks");

// Integer-scaled 4x4 example: J,J sides and G=diag(a,1/(4a)) along z=s/v.
for (let i=1n;i<=256n;i++) {
 const a=i+10n, bden=4n*a, s=2n*i+1n, v=2n*i+2n;
 const d=bden*v, g11=d*a*s/v, g22=d*s/(v*bden);
 const hard=[[0n,d,g11,0n],[-d,0n,0n,g22],[-g11,0n,0n,d],[0n,-g22,-d,0n]];
 const pf4=M=>M[0][1]*M[2][3]-M[0][2]*M[1][3]+M[0][3]*M[1][2];
 if (pf4(hard)*4n*v*v!==d*d*(4n*v*v-s*s)||pf4(hard)<=0n) throw Error("large-channel loop branch");
 hard[1][3]=0n;hard[3][1]=0n;
 if(pf4(hard)!==d*d)throw Error("rank-one hard factor");
}
console.log("512 large-leading-channel and rank-one checks passed");

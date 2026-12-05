// Exact source-joint Pf Schur, 4-row wedge signs, and through-zero null-pair behavior.
const p=1009,M=x=>((x%p)+p)%p;
const Z=(n,m=n)=>Array.from({length:n},()=>Array(m).fill(0));
const tr=A=>A[0].map((_,j)=>A.map(r=>r[j]));
const mul=(A,B)=>A.map(row=>B[0].map((_,j)=>M(row.reduce((s,x,i)=>s+x*B[i][j],0))));
const plus=(A,B,t=1)=>A.map((r,i)=>r.map((x,j)=>M(x+t*B[i][j])));
function pf(A){if(!A.length)return 1;if(A.length===2)return M(A[0][1]);
 return M(A[0].slice(1).reduce((s,x,i)=>s+(i%2===0?1:-1)*x*pf(A.filter((_,j)=>j!==0&&j!==i+1).map(r=>r.filter((_,j)=>j!==0&&j!==i+1))),0))}
const pow=(x,n)=>{let y=1;while(n){if(n%2)y=M(y*x);x=M(x*x);n=Math.floor(n/2)}return y};
function inv(A){const n=A.length,B=A.map((r,i)=>[...r,...Array.from({length:n},(_,j)=>+(i===j))]);
for(let k=0;k<n;k++){let i=k;while(i<n&&!B[i][k])i++;if(i===n)return null;
[B[i],B[k]]=[B[k],B[i]];const z=pow(B[k][k],p-2);B[k]=B[k].map(x=>M(z*x));
for(let j=0;j<n;j++)if(j!==k){const z=B[j][k];B[j]=B[j].map((x,k0)=>M(x-z*B[k][k0]));}}
return B.map(r=>r.slice(n));}
const cat=(A,B,C,D)=>[...A.map((r,i)=>[...r,...B[i]]),...C.map((r,i)=>[...r,...D[i]])];
const neg=A=>A.map(r=>r.map(x=>M(-x)));
const aug=(A,V)=>cat(A,V,neg(tr(V)),Z(V[0].length));
let seed=55,cnt=0,zeros=0;const r=()=>{seed=48271*seed%2147483647;return seed%p};
const ok=x=>{if(!x)throw Error("exact pole audit");cnt++};
function skew(n){const A=Z(n);for(let i=0;i<n;i++)for(let j=i+1;j<n;j++){A[i][j]=r();A[j][i]=M(-A[i][j]);}return A;}
for(let j=0;j<240;j++){
const n=j%2?4:2,H=skew(2),Hi=inv(H);if(!Hi)continue;
const S=skew(n),T=Array.from({length:n},()=>[r(),r()]);
if(j%3===0){for(let i=0;i<n;i++){S[0][i]=S[i][0]=0;S[1][i]=S[i][1]=0;}zeros++}
const Ml=plus(S,mul(mul(T,Hi),tr(T)),-1),A=cat(Ml,T,neg(tr(T)),H);
ok(pf(A)===M(pf(H)*pf(S)));
for(const k of [2,4]){
const V=Array.from({length:n+2},()=>Array.from({length:k},r));
const Vh=V.slice(n),Vs=plus(V.slice(0,n),mul(mul(T,Hi),Vh),-1),C=mul(mul(tr(Vh),Hi),Vh);
const lowaug=cat(S,Vs,neg(tr(Vs)),C);
ok(pf(aug(A,V))===M(pf(H)*pf(lowaug)));
const Si=inv(S);
if(Si)ok(pf(aug(S,Vs))===M(pf(S)*pf(mul(mul(tr(Vs),Si),Vs))));
if(n===2&&k===4)ok(pf(aug(S,Vs))===0);
}
}
console.log(cnt+" exact pole/low-Schur assertions, "+zeros+" constructed singular low Schurs");
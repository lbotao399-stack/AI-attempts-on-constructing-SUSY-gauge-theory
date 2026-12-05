const P=1000003, mod=x=>((x%P)+P)%P;
const pow=(a,n)=>{let b=1;for(a=mod(a);n;n=Math.floor(n/2),a=mod(a*a))if(n%2)b=mod(b*a);return b};
const inv=a=>{if(!mod(a))throw Error("zero");return pow(a,P-2)};
const mat=(n,m,f)=>Array.from({length:n},(_,i)=>Array.from({length:m},(_,j)=>mod(f(i,j))));
const mul=(A,B)=>mat(A.length,B[0].length,(i,j)=>A[i].reduce((q,a,k)=>mod(q+a*B[k][j]),0));
const tr=A=>mat(A[0].length,A.length,(i,j)=>A[j][i]);
function invM(A){let n=A.length;let X=mat(n,2*n,(i,j)=>j<n?A[i][j]:+(j-n===i));for(let k=0;k<n;k++){let r=k;while(r<n&&!X[r][k])r++;if(r===n)throw Error("matrix");[X[k],X[r]]=[X[r],X[k]];let a=inv(X[k][k]);X[k]=X[k].map(v=>mod(v*a));for(let i=0;i<n;i++){if(i===k)continue;let z=X[i][k];X[i]=X[i].map((v,j)=>mod(v-z*X[k][j]));}}return X.map(x=>x.slice(n))}
let checks=0,zeros=0;
for(const b of [3,9,27])for(const M of [6,12,18]){
 const N=b*M,H=(b-1)/2,u=mod(2*inv(b+1)), y=mod(u*b), y2=mod(y*y), u2=mod(u*u);
 const C=mat(N,N,(x,z)=>Math.sign(x-z)), B=mat(M,N,(i,x)=>+(Math.floor(x/b)===i)), D=mat(M,M,(i,j)=>Math.sign(i-j));
 const S=mul(mul(B,C),tr(B));for(let i=0;i<M;i++)for(let j=0;j<M;j++){if(S[i][j]!==mod(b*b*D[i][j]))throw Error("compression");checks++}
 const E=mul(D,D), R=invM(mat(M,M,(i,j)=>+(i===j)-y2*E[i][j]));
 const L=mul(mul(C,tr(B)),mul(mul(D,R),mul(B,C)));
 const rho=mod((1-y)*inv(mod(1+y))), den=inv(mod(mod((1+y)**2)*(1+pow(rho,M))));
 for(let s=1;s<M;s++){
  const closed=mod(mod(pow(rho,s-1)+pow(rho,M-s-1))*den);
  if(mul(D,R)[s][0]!==closed)throw Error("coarse Fourier");checks++;
  for(let q=0;q<b;q++){
   const t=(s*b+q), delta=q-H, c=mod(2*delta*inv(b)), a=mod(1-y2*mod(c*c));
   const got=mod(C[t][q]+u2*L[t][q]), want=mod(a*closed);
   if(got!==want)throw Error([b,M,s,q,got,want]);checks++;
   if(b%4===3 && Math.abs(delta)===(b+1)/4){if(got)throw Error("phase zero");zeros++}
  }
 }
}
console.log([checks,zeros]);

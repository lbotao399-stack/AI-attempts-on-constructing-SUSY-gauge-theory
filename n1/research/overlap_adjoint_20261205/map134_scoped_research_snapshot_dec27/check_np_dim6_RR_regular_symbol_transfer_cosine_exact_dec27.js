// Exact finite exterior check of regular normal-symbol open/retained pair formula mod p.
// Run node check.js. No physical covariance sign claim.
const p=1009, mod=x=>((x%p)+p)%p;
const inv=x=>{let y=1,a=mod(x),n=p-2;if(!a)throw Error("singular");while(n){if(n&1)y=mod(y*a);a=mod(a*a);n>>=1;}return y;};
const rat=(a,b)=>mod(a*inv(b));
const zeros=(n,m)=>Array.from({length:n},()=>Array(m).fill(0));
const mul=(A,B)=>A.map(r=>B[0].map((_,j)=>mod(r.reduce((s,x,i)=>s+x*B[i][j],0))));
const tr=A=>A[0].map((_,j)=>A.map(r=>r[j]));
const add=(A,B,k=1)=>A.map((r,i)=>r.map((x,j)=>mod(x+k*B[i][j])));
const invert=A=>{let n=A.length,X=A.map((r,i)=>r.concat(Array.from({length:n},(_,j)=>+(i===j))));for(let j=0;j<n;j++){let k=X.findIndex((r,i)=>i>=j&&r[j]);if(k<0)throw Error("singular matrix");[X[j],X[k]]=[X[k],X[j]];let z=inv(X[j][j]);X[j]=X[j].map(x=>mod(x*z));for(let i=0;i<n;i++)if(i!==j){let a=X[i][j];X[i]=X[i].map((x,k)=>mod(x-a*X[j][k]));}}return X.map(r=>r.slice(n));};
const poly=(n)=>Array(1<<n).fill(0);
const sign=(a,b)=>{let d=0;for(let i=0;i<16;i++)if(a>>i&1)for(let j=0;j<i;j++)if(b>>j&1)d^=1;return d?-1:1;};
const pmul=(A,B)=>{let C=Array(A.length).fill(0);for(let a=0;a<A.length;a++)if(A[a])for(let b=0;b<B.length;b++)if(B[b]&&!(a&b))C[a|b]=mod(C[a|b]+sign(a,b)*A[a]*B[b]);return C;};
const padd=(A,B,k=1)=>A.map((x,i)=>mod(x+k*B[i]));
const char=C=>{let n=C.length,Q=poly(n),P=poly(n),T=poly(n);P[0]=T[0]=1;for(let i=0;i<n;i++)for(let j=i+1;j<n;j++)Q[(1<<i)|(1<<j)]=C[i][j];for(let k=1;k<=n/2;k++){T=pmul(T,Q).map(x=>mod(x*inv(k)));P=padd(P,T);}return P;};
const X=(F,j,adj=false)=>{let G=Array(F.length).fill(0),n=Math.log2(F.length);for(let a=0;a<F.length;a++)if(F[a]){if(adj){if(!(a>>j&1))G[a|(1<<j)]=mod(G[a|(1<<j)]+sign(a,1<<j)*F[a]);}else if(a>>j&1){let b=a^(1<<j);G[b]=mod(G[b]+sign(b,1<<j)*F[a]);}}return G;};
const L=(F,A,B)=>{let G=Array(F.length).fill(0);for(let j=0;j<A.length;j++){G=padd(G,X(F,j),A[j]);G=padd(G,X(F,j,true),B[j]);}return G;};
const substitute=(F,S)=>{let m=S.length,n=S[0].length,G=poly(m);for(let a=0;a<(1<<n);a++)if(F[a]){let P=poly(m);P[0]=F[a];for(let j=0;j<n;j++)if(a>>j&1){let Q=poly(m);for(let i=0;i<m;i++)Q[1<<i]=S[i][j];P=pmul(P,Q);}G=padd(G,P);}return G;};
const graph=t=>{let C=zeros(4,4);C[0][3]=t;C[3][0]=mod(-t);C[1][2]=mod(-t);C[2][1]=t;return C;};
const frame=(c,s)=>{let A=zeros(4,4),B=zeros(4,4);A[0][1]=s;B[0][2]=c;A[1][0]=mod(-s);B[1][3]=c;A[2][2]=s;B[2][1]=mod(-c);A[3][3]=s;B[3][0]=c;return [A,B];};
const blk=(A,B)=>{let X=zeros(A.length+B.length,A.length+B.length);for(let i=0;i<A.length;i++)for(let j=0;j<A.length;j++)X[i][j]=A[i][j];for(let i=0;i<B.length;i++)for(let j=0;j<B.length;j++)X[i+A.length][j+A.length]=B[i][j];return X;};
const assert=(yes,msg)=>{if(!yes)throw Error(msg);};let ct=0;
for(const cfg of [
 [rat(3,5),rat(4,5),rat(5,13),rat(12,13),rat(1,2),rat(1,3),rat(8,17),rat(15,17),false],
 [rat(3,5),rat(4,5),rat(3,5),rat(-4,5),rat(1,3),rat(1,3),1,0,true],
 [rat(8,17),rat(15,17),rat(5,13),rat(12,13),rat(2,3),rat(1,4),rat(3,5),rat(-4,5),false]
]){
 let [c0,s0,c1,s1,a,b,ch,sh,zero]=cfg,Cf=blk(graph(rat(s0,c0)),graph(rat(s1,c1))),S=zeros(4,8);for(let i=0;i<4;i++){S[i][i]=a;S[i][i+4]=b;}
 let Cc=mul(mul(S,Cf),tr(S)),[A0,B0]=frame(c0,s0),[A1,B1]=frame(c1,s1),Af=blk(A0,A1),Bf=blk(B0,B1),[Ah,Bh]=frame(ch,sh),Mf=add(Bf,mul(Af,Cf),-1),Mh=add(Bh,mul(Ah,Cc),-1),V=mul(mul(Mf,tr(S)),invert(Mh)),F=char(Cf),G=char(Cc);
 assert(substitute(F,S).every((x,i)=>x===G[i]),"Gaussian substitution");
 if(zero)assert(Cc.every(r=>r.every(x=>x===0)),"centered zero");
 for(let i=0;i<8;i++){
  let Lfi=substitute(L(F,Af[i],Bf[i]),S),Lci=poly(4);for(let a=0;a<4;a++)Lci=padd(Lci,L(G,Ah[a],Bh[a]),V[i][a]);
  assert(Lfi.every((x,k)=>x===Lci[k]),"single regular transfer");ct++;
  for(let j=0;j<8;j++){
   let Aij=substitute(L(L(F,Af[j],Bf[j]),Af[i],Bf[i]),S),Bij=poly(4);for(let a=0;a<4;a++)for(let b=0;b<4;b++)Bij=padd(Bij,L(L(G,Ah[b],Bh[b]),Ah[a],Bh[a]),mod(V[i][a]*V[j][b]));
   let d=mod(Aij[0]-Bij[0]);Bij=padd(Bij,G,d);
   assert(Aij.every((x,k)=>x===Bij[k]),"pair with internal scalar");
   let term=mul(mul(V,mul(Ah,tr(Mh))),tr(V))[i][j];
   assert(term===mod(Aij[0]-d),"terminal pair formula");ct+=2;
  }
 }
}
for(const [c,s] of [[rat(3,5),rat(4,5)],[rat(5,13),rat(12,13)],[1,0],[rat(8,17),rat(-15,17)]]){
 const [A,B]=frame(c,s),M=add(B,mul(A,graph(rat(s,c))),-1),MM=mul(M,tr(M));
 for(let i=0;i<4;i++)for(let j=0;j<4;j++){assert(MM[i][j]===(i===j?inv(mod(c*c)):0),"cosine block norm");ct++;}
}
console.log("PASS",ct,"exact modular comparisons (including Cc=0, cosine block norms)");
// Focused exact replay; no Monte Carlo and no assertion about ambient measure.
const p=1000003,m=x=>(x%p+p)%p;
function inv(x){x=m(x);if(!x)throw Error('zero');let y=1,e=p-2;while(e){if(e%2)y=m(x*y);x=m(x*x);e=Math.floor(e/2)}return y}
let ct=0;const eq=(x,y)=>{if(m(x)!==m(y))throw Error('mismatch');ct++};
const I=n=>Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>+(i===j)));
const tr=A=>A[0].map((_,i)=>A.map(r=>r[i]));
const mm=(A,B)=>A.map(r=>B[0].map((_,j)=>r.reduce((a,v,k)=>m(a+v*B[k][j]),0)));
const madd=(A,B)=>A.map((r,i)=>r.map((v,j)=>m(v+B[i][j])));
function Mi(A){let n=A.length;let M=A.map((r,i)=>[...r,...I(n)[i]]);for(let i=0;i<n;i++){let j=i;while(j<n&&!M[j][i])j++;if(j===n)throw Error('singular');[M[i],M[j]]=[M[j],M[i]];let d=inv(M[i][i]);M[i]=M[i].map(x=>m(x*d));for(let h=0;h<n;h++)if(h!==i){let z=M[h][i];M[h]=M[h].map((v,k)=>m(v-z*M[i][k]));}}return M.map(r=>r.slice(n))}
for(let n=6;n<=96;n+=6)for(let k=1;k<=9;k++){
 const d=Array.from({length:n/2},(_,i)=>m((k+i+3)*inv(k+i+2)));
 const a=d.concat(d.slice().reverse().map(inv));
 const ai=a.map(inv),D=I(n).map((r,i)=>r.map(x=>m(x*a[i])));
 for(let i=1;i<n;i++)D[i][i-1]=m(-1);
 D[0][n-1]=1;
 const V=Mi(D),size=ai.reduce((acc,x)=>m(acc*x),1);eq(size,1);
 for(let s=0;s<n;s++){
  let prod=1;
  for(let del=0;del<n;del++){const t=(s+del)%n;prod=m(prod*ai[t]);eq(V[t][s],m((t<s?-1:1)*prod*inv(1+size)));}
 }
}
function gm(A,B){return A.map(r=>B[0].map((_,j)=>r.reduce((a,v,k)=>a+v*B[k][j],0n)))}
const spd=i=>[[BigInt(i+1),BigInt(i-1)],[BigInt(i-1),BigInt(i+2)]];
for(let n=1;n<=64;n++)for(let k=1;k<=13;k++){
 let P=[[1n,0n],[0n,1n]];
 for(let j=0;j<n;j++)P=gm(spd(k+j),P);
 const G=gm(tr(P),P),H=gm(gm(tr(P),spd(n+k)),P);
 let Q=[[1n,0n],[0n,1n]];
 for(let j=0;j<n;j++)Q=gm(spd(k+j),Q);
 Q=gm(spd(n+k),Q);
 for(let j=n-1;j>=0;j--)Q=gm(spd(k+j),Q);
 if(Q.some((r,i)=>r.some((x,j)=>x!==H[i][j])))throw Error('palindrome mismatch');ct+=4;
 for(const T of [G,H]){if(T[0][0]<=0||T[0][0]*T[1][1]-T[0][1]*T[1][0]<=0)throw Error('not SPD');ct+=2;}
}
for(let q=1;q<=400;q++){
 const H=[[q+2,q+7],[3*q+4,q+1]],A=[[q-1,2*q+3],[5*q+1,7*q]];
 const B=[[q+8,q+3],[7*q+2,q]],C=tr(B);
 const hm=Mi(H), bh=mm(B,hm),hc=mm(hm,C);
 const S=madd(A,mm(bh,C).map(r=>r.map(x=>m(-x))));
 let Si;
 try{Si=Mi(S)}catch(e){if(e.message==='singular')continue;throw e}
 const X=A.map((r,i)=>[...r,...B[i]]).concat(C.map((r,i)=>[...r,...H[i]]));
 const Xm=Mi(X);
 const d=mm(mm(hc,Si),bh),ud=mm(Si,bh),ld=mm(hc,Si);
 for(let i=0;i<2;i++)for(let j=0;j<2;j++){eq(Xm[i][j],Si[i][j]);eq(Xm[i][j+2],-ud[i][j]);eq(Xm[i+2][j],-ld[i][j]);eq(Xm[i+2][j+2],hm[i][j]+d[i][j]);}
}
console.log('passed '+ct+' exact AP, positive palindrome and Schur assertions');

// passed 497904 exact AP, positive palindrome and Schur assertions

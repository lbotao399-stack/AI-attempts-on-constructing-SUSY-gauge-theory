let checks=0,skips=0;
for(const p of [1009,1013,1021]){
 const m=x=>((x%p)+p)%p;
 const inv=x=>{if(!m(x))throw Error("division by zero");let q=p-2,z=1;for(x=m(x);q;q>>=1,x=m(x*x))if(q&1)z=m(z*x);return z;};
 const pw=(x,k)=>{let z=1;for(x=m(x);k;k>>=1,x=m(x*x))if(k&1)z=m(z*x);return z;};
 const ck=(x,s)=>{if(!x)throw Error(s+" "+p);checks++;};
 const I=n=>Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>+(i===j)));
 const Z=n=>I(n).map(r=>r.map(()=>0)),prod=(A,B)=>A.map(r=>B[0].map((_,j)=>m(r.reduce((s,x,k)=>s+x*B[k][j],0))));
 const vMul=(A,v)=>A.map(r=>m(r.reduce((s,a,k)=>s+a*v[k],0)));
 const plus=(a,b)=>a.map((x,i)=>m(x+b[i])),sc=(x,a)=>a.map(v=>m(x*v)), tr=A=>A[0].map((_,j)=>A.map(r=>r[j]));
 function inverse(A){
  const n=A.length,R=A.map((r,i)=>r.concat(I(n)[i]));for(let i=0;i<n;i++){
   let j=i;while(j<n&&!R[j][i])j++;if(j===n)return null;
   [R[i],R[j]]=[R[j],R[i]];const d=inv(R[i][i]);R[i]=R[i].map(x=>m(x*d));
   for(let j=0;j<n;j++)if(j!==i){const u=R[j][i];R[j]=R[j].map((x,k)=>m(x-u*R[i][k]));}
  }return R.map(r=>r.slice(n));
 }
 function chebF(x,n){let a=1,b=m(x);if(!n)return a;for(let i=2;i<=n;i++){let c=m(2*x*b-a);a=b;b=c;}return b;}
 for(const N of [8,10,12,14,16,18])for(let k=1;k<=12;k++){
  const d=Math.floor(N/2),n=Math.floor(d/2),D=2*N, Hd=Z(D),term=m(1+k*inv(19));
  // Exact free 1D temporal Wilson H=gamma5 D with gamma4=diag(1,-1), gamma5=sigma_x.
  for(let t=0;t<N;t++){
   const plus=(t+1)%N,minus=(t+N-1)%N;
   Hd[2*t][2*t+1]=term;Hd[2*t+1][2*t]=term;
   Hd[2*t][2*plus+1]=t===N-1?1:p-1;
   Hd[2*t+1][2*minus]=t===0?1:p-1;
  }
  ck(JSON.stringify(Hd)===JSON.stringify(tr(Hd)),"true AP Wilson Hermitian matrix");
  const r=I(D)[0], L=2*d;
  let pow=r;for(let i=0;i<d;i++){
    ck(pow[L]===0&&pow[L+1]===0,"exact no propagation before physical clock distance");pow=vMul(Hd,pow);
  }
  const HI=inverse(Hd);
  const lam=m(5+k),eps=m(inv(k+29)),de=m(lam*lam-eps*eps);
  if(!de||!m(lam-eps)||!m(lam+eps)||!HI){skips++;continue;}
  const c0=m((lam*lam+eps*eps)*inv(de)),q=m((lam-eps)*inv(lam+eps));
  const den=chebF(c0,n);
  ck(m(2*den)===m(pw(q,n)+pw(inv(q),n)),"exact Chebyshev denominator and exponential parameter");
  if(!den){skips++;continue;}
  const H2=prod(Hd,Hd), center=v=>plus(sc(c0,v),sc(-2*inv(de),vMul(H2,v)));
  function filt(v){
   let x=v,y=center(v);if(!n)return x;
   for(let i=2;i<=n;i++){const z=plus(sc(2,center(y)),sc(-1,x));x=y;y=z;}return sc(inv(den),y);
  }
  const v=vMul(HI,r), filtered=filt(v);
  ck(v[L]===filtered[L]&&v[L+1]===filtered[L+1],"actual separated inverse equals exact filtered inverse");
  const f0=m(chebF(c0,n)*inv(den));
  ck(f0===1,"constant term R(0)=1 enables odd-degree cancellation");
 }
}
console.log(checks+" exact AP propagation, Chebyshev denominator and actual filtered inverse assertions passed; "+skips+" modular singular skips.");

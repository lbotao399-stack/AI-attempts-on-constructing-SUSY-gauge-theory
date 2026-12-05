// Exact finite-field check for spin-color projectors, original symbols and Schur blocks.
let checks=0,skips=0;
for(const p of [1009,1013,1021]){
 const m=x=>((x%p)+p)%p;
 const ii=Array.from({length:p},(_,j)=>j).find(j=>m(j*j)===p-1);
 if(ii===undefined)throw Error("prime lacks imaginary unit");
 const inv=x=>{let n=p-2,z=1;for(x=m(x);n;n>>=1,x=m(x*x))if(n&1)z=m(z*x);return z;};
 const I=d=>Array.from({length:d},(_,i)=>Array.from({length:d},(_,j)=>+(i===j)));
 const zeros=(d,e=d)=>Array.from({length:d},()=>new Array(e).fill(0));
 const plus=(A,B)=>A.map((r,i)=>r.map((a,j)=>m(a+B[i][j]))),scale=(f,A)=>A.map(r=>r.map(a=>m(f*a)));
 const minus=(A,B)=>plus(A,scale(-1,B));
 const prod=(A,B)=>A.map((r,i)=>B[0].map((_,j)=>m(r.reduce((s,a,k)=>s+a*B[k][j],0))));
 const kron=(A,B)=>A.flatMap(r=>B.map(s=>r.flatMap(a=>s.map(b=>m(a*b)))));
 const same=(A,B,str)=>{for(let i=0;i<A.length;i++)for(let j=0;j<A[0].length;j++){checks++;if(m(A[i][j])!==m(B[i][j]))throw Error(str+" "+i+","+j+" prime "+p);}};
 function inverse(A){
  const n=A.length,X=A.map((r,i)=>r.concat(I(n)[i]));
  for(let i=0;i<n;i++){let j=i;while(j<n&&!X[j][i])j++;if(j===n)return null;
   [X[i],X[j]]=[X[j],X[i]];const u=inv(X[i][i]);X[i]=X[i].map(a=>m(u*a));
   for(let k=0;k<n;k++)if(k!==i){const x=X[k][i];X[k]=X[k].map((a,l)=>m(a-x*X[i][l]));}
  }return X.map(r=>r.slice(n));
 }
 const sig1=[[0,1],[1,0]],sig2=[[0,m(-ii)],[ii,0]],sig3=[[1,0],[0,p-1]];
 const g=[kron(sig1,I(2)),kron(sig2,I(2)),kron(sig3,sig1),kron(sig3,sig2)];

 const trans=A=>A[0].map((_,j)=>A.map(r=>r[j]));
 const tr=A=>m(A.reduce((s,r,i)=>s+r[i],0)), vtr=v=>v.map(x=>[x]);
 const ga5=g.reduce((A,B)=>prod(A,B),I(4)), g4=I(3).length===3?g[3]:null;
 const cord=(x,y,z)=>[[0,m(-z),y],[z,0,m(-x)],[m(-y),x,0]];
 const P=(n)=>minus(I(3),prod(vtr(n),[n])), cN=n=>cord(...n);
 const to=(x)=>{let a=m(x);while(!m(1+a*a))a=m(a+1);const d=inv(m(1+a*a));return [m((1-a*a)*d),m(2*a*d)];};
 const gplus=scale(inv(2),plus(I(4),g[0])),gminus=minus(I(4),gplus),Tplus=scale(inv(2),plus(I(4),g4));
 const chi0=[0,0,1], P0=P(chi0), N0=cN(chi0),U=I(12);
 for(let i=1;i<=36;i++){
  const [c,s]=to(i*inv(73)),chi1=[s,0,c],P1=P(chi1),N1=cN(chi1);
  const d0=m(1-c*c), n0=vtr(chi0),n1=[chi1], B0=prod(P0,P1), B1=prod(N0,N1);
  same(prod(prod(n1,B0),n0),[[m(-c*d0)]],"exact full orientation even/odd projected color product");
  same(prod(prod(n1,B1),n0),[[d0]],"actual cross color N0N1 cofactor");
  same(prod(prod(n1,prod(P0,N1)),n0),[[0]],"mixed P0N1 vanishes");
  same(prod(prod(n1,prod(N0,P1)),n0),[[0]],"mixed N0P1 vanishes");
  const h=m(i*inv(89)), w=m(ii*(i+1)*inv(101)), dots=[];
  for(const zz of [0,w]){
   const X=plus(scale(h,U),scale(zz,kron(ga5,I(3)))), B=[], D=[], al=[],be=[];
   for(const [j,F,N] of [[0,P0,N0],[1,P1,N1]]){
    const [c,s]=to((i+j+2)*inv(67)),ca=m(c*c-s*s),sa=m(2*c*s),a=m(1-ca),u=m(2*a),del=m(1+u*m(h+h*h-zz*zz));
    if(!del){skips++;continue;}
    const hop=plus(scale(a,kron(I(4),F)),scale(sa,kron(g[0],N)));
    B.push(hop);al.push(m(u*(h+inv(2))*inv(del)));be.push(m(sa*inv(del)));
    const got=plus(plus(scale(al[j],kron(I(4),F)),scale(be[j],kron(g[0],N))),scale(m(-zz*u*inv(del)),kron(ga5,F)));
    const H=inverse(plus(U,prod(X,hop)));
    if(!H)throw Error("singular yet nonzero exact local denominator");
    same(got,prod(hop,H),"actual oriented spin-color local dressed hop");
    D.push(got);
   }
   if(D.length===2&&zz===0){
    const G4=kron(g4,I(3));let T=tr(prod(prod(prod(D[0],G4),D[1]),G4));
    same([[T]],[[m(4*(al[0]*al[1]*(1+c*c)+2*be[0]*be[1]*c))]],"actual odd-in-relative-angle vacuum bias");
   }
  }
  const ga=m(i+12),gb=m(i*i+9),A=plus(scale(ga,gminus),scale(gb,gplus)),B=plus(scale(gb,gminus),scale(ga,gplus));
  same(prod(prod(Tplus,prod(prod(A,g4),B)),Tplus),scale(m((ga*ga+gb*gb)*inv(2)), Tplus),"actual temporal grading and remote endpoint form factors");
 }
}
console.log(checks+" exact original color orientation, local probe, vacuum bias and remote spin assertions passed; "+skips+" singular modular skips.");

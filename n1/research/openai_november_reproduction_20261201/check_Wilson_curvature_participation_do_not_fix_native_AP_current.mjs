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
 const js=[[[0,0,0],[0,0,-1],[0,1,0]],[[0,0,1],[0,0,0],[-1,0,0]],[[0,-1,0],[1,0,0],[0,0,0]]].map(A=>scale(ii,A));
 const J=js.map(A=>kron(I(4),A)),G=g.map(A=>kron(A,I(3))),u=I(12),nul=zeros(12);
 const K0=plus(prod(G[0],J[0]),prod(G[1],J[1])),R=scale(ii,prod(G[0],G[1])), Ksq=prod(K0,K0);
 const Q=scale(inv(2),Ksq),P=minus(u,Q);

 const anti=(A,B)=>plus(prod(A,B),prod(B,A));
 const trig=x=>{const d=inv(m(1+x*x));if(!d)throw Error("denominator");return [m((1-x*x)*d),m(2*x*d)];};
 const mulQ=([a,b,c,d],[w,x,y,z])=>[m(a*w-b*x-c*y-d*z),m(a*x+b*w+c*z-d*y),m(a*y-b*z+c*w+d*x),m(a*z+b*y-c*x+d*w)];
 const rev=([a,b,c,d])=>[a,m(-b),m(-c),m(-d)];
 for(const b of [1,3]){
  const Kab=plus(prod(G[0],J[0]),prod(G[b],J[1])),kb2=prod(Kab,Kab);
  const Pr=minus(u,scale(inv(2),kb2)),Qr=minus(u,Pr);
  same(prod(Pr,Kab),nul,"both plane extremal kinetic kernels");
  same(prod(Qr,kb2),scale(2,Qr),"both exact complementary gaps");
  same(prod(prod(Pr,J[1]),Pr),nul,"time-mixed color projection");
  same(prod(prod(Pr,G[3]),Pr),b===3?nul:prod(G[3],Pr),"AP gamma transverse for time-mixed case only");
  for(let k=1;k<=22;k++){
   if(!m(1+(k*inv(41))**2)||!m(1+(k*inv(53))**2))continue;
   const [ct,st]=trig(m(k*inv(41))),[cw,sw]=trig(m(k*inv(53))),a=m(1-ct);
   const W=scale(a,minus(u,prod(J[2],J[2]))),Y=scale(st,Kab);
   const D0=plus(W,scale(ii,Y));same(prod(D0,Pr),nul,"actual mass match at central reference");
   if(b===1){
    const A=plus(W,scale(1-cw,u)), M=plus(A,scale(ii,Y)),Ms=minus(A,scale(ii,Y));
    const D=plus(M,scale(ii*sw,G[3])),Ds=minus(Ms,scale(ii*sw,G[3]));
    same(prod(Ds,D),plus(prod(Ms,M),scale(m(sw*sw),u)),"original AP gap square no commutator loss");
    same(prod(D,Pr),prod(plus(scale(1-cw,u),scale(ii*sw,G[3])),Pr),"actual extremal AP branch exact");
   }else{
    const C2=minus(u,scale(a,prod(J[1],J[1])));
    const dw=plus(scale(1-cw,C2),scale(sw*st,J[1]));
    const dk=scale(ii,prod(G[3],plus(scale(sw,C2),scale((cw-1)*st,J[1]))));
    const F=plus(D0,plus(dw,dk));
    same(prod(prod(Pr,F),Pr),prod(prod(Pr,minus(scale(1-cw,C2),scale(ii*sw*a,prod(G[3],prod(J[1],J[1]))))),Pr),"time-mixed direct no unsuppressed AP shift");
   }
   const A=[ct,st,0,0],B=[ct,0,st,0],Qlist=[];
   for(const x of [-1,1])for(const y of [-1,1]){
    const X=x>0?A:rev(A),Y=y>0?B:rev(B);
    Qlist.push((x*y>0?[X,Y,rev(X),rev(Y)]:[Y,X,rev(Y),rev(X)]).reduce(mulQ));
   }
   const F12=Qlist.reduce((a,b)=>a.map((x,i)=>m(x+b[i])),[0,0,0,0]);
   same([F12.slice(1)],[[0,0,m(8*ct*ct*st*st)]],"literal four rooted clover leaves exact neutral color");
  }
 }
}
console.log(checks+" exact original AP plane, extremal kernels, and literal clover dark color assertions passed; "+skips+" singular modular fixtures skipped.");

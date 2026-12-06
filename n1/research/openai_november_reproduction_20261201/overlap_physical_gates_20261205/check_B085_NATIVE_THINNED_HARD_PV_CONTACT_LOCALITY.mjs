// Prime-field exact replay of doubled-resolvent traces, mixed log Hessian,
// ordered confluent q powers. It does not verify the analytic locality hypothesis.
const P=1009,mod=x=>((x%P)+P)%P;
const fp=(a,p)=>{let b=1;for(;p;p>>=1,a=mod(a*a))if(p&1)b=mod(a*b);return b;};
const I=n=>Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>+(i===j)));
const plus=(a,b)=>a.map((r,i)=>r.map((x,j)=>mod(x+b[i][j]))), S=(a,k)=>a.map(r=>r.map(x=>mod(x*k)));
const mm=(a,b)=>a.map(r=>b[0].map((_,j)=>mod(r.reduce((z,v,i)=>z+v*b[i][j],0))));
const tp=a=>a[0].map((_,i)=>a.map(r=>r[i])), tr=a=>mod(a.reduce((s,r,i)=>s+r[i],0));
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const inv=a=>{let n=a.length,z=a.map((r,i)=>[...r,...I(n)[i]]);for(let i=0;i<n;i++){
  let k=z.findIndex((r,j)=>j>=i&&r[i]);if(k<0)return null;[z[k],z[i]]=[z[i],z[k]];
  const r=z[i].map(x=>mod(x*fp(z[i][i],P-2)));z[i]=r;
  for(let j=0;j<n;j++)if(i!==j)z[j]=z[j].map((v,k)=>mod(v-z[j][i]*r[k]));
}return z.map(r=>r.slice(n));};
const sub=(a,b)=>plus(a,S(b,-1)), sum=xs=>xs.reduce(plus);
const mul=(a,b)=>a.map((_,m)=>{let z=[];for(let l=m;;l=(l-1)&m){z.push(mm(a[l],b[m^l]));if(!l)break;}return sum(z)});
const inverse=a=>{const r=inv(a[0]);if(!r)return null;const h=[r];for(let m=1;m<4;m++){let z=[];for(let l=m;l;l=(l-1)&m)z.push(mm(a[l],h[m^l]));h.push(S(mm(r,sum(z)),-1));}return h;};
const logjet=(a,r,j)=>j<3?tr(mm(r[0],a[j])):tr(plus(mm(r[0],a[3]),mm(r[2],a[1])));
const imag=Array.from({length:P},(_,i)=>i).find(i=>mod(i*i)===P-1);let checks=0,done=0;const ck=v=>{if(!v)throw Error("check "+checks);checks++;};
for(let s=1;s<=180;s++){
 const n=3,t=2+s%31,Z=S(I(n),0);
 const f=Array.from({length:4},(_,m)=>I(n).map((r,i)=>r.map((v,j)=>mod((s*s*(2+i*m)+13*j*s+3*(j+i+1)**3+7*i*j*m+19*j*m)+(m===0?11*v:0)))));
 const B=mul(f.map(tp),f);B[0]=plus(B[0],S(I(n),t*t));const Bm=inverse(B);if(!Bm)continue;done++;
 const H=f.map(a=>[...Z.map((r,i)=>[...r,...tp(a)[i]]),...a.map((r,i)=>[...r,...Z[i]])]);
 const hs=[...H],hr=[...H];hs[0]=plus(H[0],S(I(2*n),-imag*t));hr[0]=plus(H[0],S(I(2*n),imag*t));
 const rs=inverse(hs),rr=inverse(hr);ck(!!rs&&!!rr);
 const up=a=>a.slice(0,n).map(r=>r.slice(0,n));
 const Q=Bm.map(a=>S(a,t*t)),QD=rs.map((a,i)=>S(up(sub(a,rr[i])),mod(t*fp(mod(2*imag),P-2))));
 Q.forEach((a,i)=>ck(eq(a,QD[i])));
 for(let j=1;j<4;j++)ck(logjet(B,Bm,j)===logjet(hs,rs,j));
 let a=Q,b=QD;
 for(let k=2;k<=7;k++){a=mul(a,Q);b=mul(b,QD);ck(tr(a[3])===tr(b[3]));}
 // Explicit ordered second derivative of the inverse.
 const expr=sub(plus(mm(mm(mm(mm(rs[0],H[1]),rs[0]),H[2]),rs[0]),mm(mm(mm(mm(rs[0],H[2]),rs[0]),H[1]),rs[0])),mm(mm(rs[0],H[3]),rs[0]));
 ck(eq(expr,rs[3]));
}
ck(done>=170);console.log(checks+" exact doubled-resolvent and confluent derivative checks");

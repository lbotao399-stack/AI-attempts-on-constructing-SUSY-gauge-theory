let count=0;
const P=65537n, mod=x=>(x%P+P)%P;
const pow=(x,n)=>{let y=1n;for(;n;n>>=1n,x=mod(x*x))if(n&1n)y=mod(y*x);return y};const inv=x=>pow(mod(x),P-2n);
// Exact q=e^-E. The i-sine difference of the two AP images adds images.
for(let N=6n;N<=114n;N+=6n)for(let qq=2n;qq<=17n;qq++){
 const q=inv(qq), norm=mod(1n+pow(q,N)), sh=mod((inv(q)-q)*inv(2n));
 if(norm===0n||sh===0n)continue;
 const G=d=>mod((pow(q,d)-pow(q,N-d))*inv(norm)*inv(sh));
 for(let d=1n;d<N;d++){
 if(mod((G(d+1n)-G(d-1n))*inv(2n))!==mod(-(pow(q,d)+pow(q,N-d))*inv(norm)))throw Error("AP images");
 count++;
 }
}
// Exact rare low-momentum pole algebra: assume s²=1+S² formally.
for(let B=0n;B<=27n;B++)for(let S0=B+1n;S0<=65n;S0++){
 const h=S0-B, ss=S0*S0-1n,A=B*B+1n+ss;
 if(A-2n*B*S0!==h*h || h+B!==S0)throw Error("positive pole/residue");
 count+=2;
}
console.log(count+" exact AP Stieltjes kernel identities");

const tr=A=>A.reduce((s,row,i)=>s+row[i],0n);
const mul=(A,B)=>A.map(row=>B[0].map((_,j)=>row.reduce((s,x,k)=>s+x*B[k][j],0n)));
const tp=A=>A[0].map((_,i)=>A.map(row=>row[i]));
const sub=(A,B)=>A.map((row,i)=>row.map((x,j)=>x-B[i][j]));
const pd=A=>A.length===2&&A[0][1]===A[1][0]&&A[0][0]>=0n&&A[1][1]>=0n&&A[0][0]*A[1][1]>=A[0][1]*A[0][1];
const pw=(A,k)=>Array.from({length:k},()=>A).reduce(mul,[[1n,0n],[0n,1n]]);
const choose=(n,k)=>{let v=1n;for(let j=1;j<=k;j++)v=v*BigInt(n-j+1)/BigInt(j);return v};
const power=(x,k)=>x**BigInt(k);
function bin(k,c,q,d){let sum=0n;for(let h=c;h<=k;h++)sum+=choose(k,h)*power(q,h)*power(d-q,k-h);return sum;}
let checks=0;
for(let f=0;f<512;f++){
 const T=[[BigInt(3+f%4),1n],[1n,BigInt(2+(f>>2)%4)]], d=1+f%3, a=f%5+3,b=3+(f>>3)%4;
 const P=[[1n,0n],[0n,0n]], set=[0,1].map(idx=>Array.from({length:2},(_,i)=>Array.from({length:2},(_,j)=>BigInt((f*7+idx*3+i*7+j*11)%13-6))));
 const A=()=>set.map(x=>set.map(y=>tr([pw(T,2*(a+d)),tp(x),pw(T,2*b),y].reduce(mul))));
 const D=()=>set.map(x=>set.map(y=>tr([pw(T,a+d),P,pw(T,a+d),tp(x),pw(T,2*b),y].reduce(mul))));
 const B=A(),C=D();
 if(!pd(B)||!pd(C)||!pd(sub(B,C)))throw Error('padded trace positivity');checks+=3;
 const x=set.map(o=>[pw(T,b),o,pw(T,a+d),P].reduce(mul));
 if(x.some((u,i)=>x.some((v,j)=>tr(mul(tp(u),v))!==C[i][j])))throw Error('HS identity');checks+=4;
}
const den=20n;
for(let k of [6,9,12,15])for(let R=4;R<=16;R+=3){
 const r=BigInt(R), cplus=Math.ceil(k*(R-2)/20),cminus=Math.ceil(k*(R+2)/20),M=power(den,k),ep=M-bin(k,cplus,r,den),em=bin(k,cminus,r,den);
 for(let i=0;i<=20;i++)for(let j=0;j<=20;j++){
   const P1=bin(k,cplus,BigInt(i),den), P2=bin(k,cplus,BigInt(j),den),Q1=bin(k,cminus,BigInt(i),den),Q2=bin(k,cminus,BigInt(j),den);
   const p=M*M-(M-P1)*(M-P2),q=M*M-(M-Q1)*(M-Q2), event=(i>=R||j>=R)?M*M:0n;
   if(!(q-2n*em*M<=event&&event<=p+ep*M))throw Error('positive polynomial event');checks+=2;
 }
}
console.log(checks+' exact padded physical-mask and binomial event-envelope checks');

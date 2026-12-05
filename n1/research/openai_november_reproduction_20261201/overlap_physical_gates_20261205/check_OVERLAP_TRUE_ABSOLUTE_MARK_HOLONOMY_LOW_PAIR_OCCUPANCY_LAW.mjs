const P=65537n,m=x=>(x%P+P)%P;const pow=(x,n)=>{let y=1n;for(;n;n>>=1n,x=m(x*x))if(n&1n)y=m(y*x);return y};const inv=x=>pow(m(x),P-2n);
let count=0;
for(let N=4n;N<=128n;N*=2n){
 const w=pow(3n,(P-1n)/N);
 for(let b=0n;b<=23n;b++){
  const z0=pow(3n,b),theta=pow(z0,N),ct=m((theta+inv(theta))*inv(2n));
  for(let q=1n;q<=29n;q++){
   const sh=m((q+inv(q))*inv(2n));let lhs=1n;
   for(let j=0n;j<N;j++){
    const z=m(z0*pow(w,j)),co=m((z+inv(z))*inv(2n));
    lhs=m(lhs*(sh-co));count++;
   }
   const en=pow(q,N),ch=m((en+inv(en))*inv(2n));
   if(lhs!==m(inv(pow(2n,N-1n))*(ch-ct)))throw Error("exact shifted product");
   count++;
  }
 }
}
for(let B=0n;B<37n;B++)for(let S=1n;S<43n;S++)for(let x=-5n;x<=5n;x++){
 let h2=B*B+S*S-2n*B*x;
 if(h2-(B-x)*(B-x)!==(S-x)*(S+x))throw Error("overlap factor rationalization");
 count++;
}
console.log(count+" exact charged determinant/twisted product identities");

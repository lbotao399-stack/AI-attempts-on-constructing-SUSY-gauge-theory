from pathlib import Path
p=Path('native48_orbit_shell_sixth_interface89_near.cpp')
s=p.read_text().replace('assert(argc==9);','assert(argc==11);\n ifstream fq(argv[9]); I uq=read(fq),rq=root(I(1)-sq(uq)); bool legacy=atoi(argv[10]);')
s=s.replace('if(id==23)q=prod(q,prod(fx(3,0,0,1,u[j],r[j]).z,fx(5,0,0,-1,u[j],r[j]).z));','if(id==23){auto b=legacy?fx(3,0,0,1,u[j],r[j]).z:size(kern(2,0,u[j],uq,r[j],rq),I(256));q=prod(q,prod(b,fx(5,0,0,-1,u[j],r[j]).z));}')
s=s.replace('auto a=arc(false,l),b=arc(true,l);','auto a=arc(false,l),b=arc(true,l);')
mark=' auto arc=[&](bool fresh,int l){'
assert mark in s
s=s.replace(mark,''' auto middle=[&](int l) {
  MK A(n),B(n);
  for(int i=0;i<n;i++){
    K g=ej({5,0,0},u[i],I(0),false).p;
    g=prod(g,size(kern(8,0,u[i],uq,r[i],rq),I(256)*w[i]));
    for(int j=0;j<n;j++){
      setj(A,i*n+j,size(kernels[8][l][i*n+j],I(256)));
      setj(B,i*n+j,prod(g,size(kernels[8][l][i*n+j],I(256))));
    }
  }
  return mmk(A,B);
 };
'''+mark)
s=s.replace('   for(int e=0;e<3;e++){','   MK C=legacy?MK(n):middle(l);\n   for(int e=0;e<3;e++){')
s=s.replace('     if(fresh)p=size(p,I(256));','     if(!legacy&&e==1){int k=i*n+j; p=size({Mp(C.p,k),Mp(C.k,k)},I(1)/I(256));}\n     if(fresh)p=size(p,I(256));')
Path('if90-join/near.cpp').write_text(s)

p=Path('native48_orbit_shell_sixth_interface89_det.cpp')
s=p.read_text().replace(' ifstream f(argv[1]);',' assert(argc==10); ifstream fq(argv[8]); I uq=read(fq),rq=root(I(1)-sq(uq)); bool legacy=atoi(argv[9]);\n ifstream f(argv[1]);',1)
needle='  for(int i=0;i<n;i++){\n    V x=ext'
assert needle in s
s=s.replace(needle,'''  if(!legacy&&j==1){array<int,4> z{7,0,0,1};auto it=std::find(A.begin(),A.end(),z);assert(it!=A.end());A.erase(it);}
  for(int i=0;i<n;i++){
    V x=ext''')
s=s.replace('    if(j==8)x.p=', '    if(!legacy&&j==1){assert(cnt==0);x=vp(x,{size(kern(6,0,u[i],uq,r[i],rq),I(256)),{},{}});}\n    if(j==8)x.p=')
Path('if90-join/det.cpp').write_text(s)
